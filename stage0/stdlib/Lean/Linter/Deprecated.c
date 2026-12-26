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
double lean_float_of_nat(lean_object*);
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
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__1_value;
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
if (lean_obj_tag(v___x_11_) == 0)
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
if (lean_obj_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v___x_174_; 
v_a_173_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_173_);
lean_dec_ref_known(v___x_172_, 1);
v___x_174_ = l_Std_Time_Database_defaultGetLocalZoneRules();
if (lean_obj_tag(v___x_174_) == 0)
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
if (lean_obj_tag(v___x_148_) == 0)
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
if (lean_obj_tag(v___x_230_) == 0)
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
if (lean_obj_tag(v_a_284_) == 0)
{
lean_object* v___x_286_; 
v___x_286_ = lean_array_to_list(v_a_285_);
return v___x_286_;
}
else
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
if (lean_obj_tag(v___y_307_) == 0)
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
if (lean_obj_tag(v___x_377_) == 0)
{
uint8_t v___x_378_; 
v___x_378_ = lean_unbox(v_defValue_375_);
return v___x_378_;
}
else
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
if (lean_obj_tag(v_x_386_) == 0)
{
if (lean_obj_tag(v_x_387_) == 0)
{
uint8_t v___x_388_; 
v___x_388_ = 1;
return v___x_388_;
}
else
{
uint8_t v___x_389_; 
v___x_389_ = 0;
return v___x_389_;
}
}
else
{
if (lean_obj_tag(v_x_387_) == 0)
{
uint8_t v___x_390_; 
v___x_390_ = 0;
return v___x_390_;
}
else
{
lean_object* v_val_391_; lean_object* v_val_392_; uint8_t v___x_393_; 
v_val_391_ = lean_ctor_get(v_x_386_, 0);
v_val_392_ = lean_ctor_get(v_x_387_, 0);
v___x_393_ = lean_name_eq(v_val_391_, v_val_392_);
return v___x_393_;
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
uint8_t v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; uint8_t v___y_523_; lean_object* v_toCold_524_; lean_object* v___y_525_; lean_object* v___y_554_; lean_object* v___y_555_; uint8_t v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; uint8_t v___y_559_; uint8_t v___y_560_; lean_object* v___y_561_; lean_object* v___y_581_; lean_object* v___y_582_; uint8_t v___y_583_; uint8_t v___y_584_; lean_object* v___y_585_; uint8_t v___y_586_; lean_object* v___y_587_; uint8_t v___y_591_; uint8_t v___y_592_; uint8_t v___x_602_; uint8_t v___y_604_; uint8_t v___x_610_; 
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
lean_ctor_set(v___x_529_, 1, v___y_520_);
lean_inc_ref(v___y_521_);
lean_inc_ref(v___y_519_);
v___x_530_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_530_, 0, v___y_519_);
lean_ctor_set(v___x_530_, 1, v___y_518_);
lean_ctor_set(v___x_530_, 2, v___y_522_);
lean_ctor_set(v___x_530_, 3, v___y_521_);
lean_ctor_set(v___x_530_, 4, v___x_529_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5, v___y_523_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5 + 1, v___y_517_);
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
v_fileName_562_ = lean_ctor_get(v___y_557_, 0);
v_fileMap_563_ = lean_ctor_get(v___y_557_, 1);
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
if (v___y_559_ == 0)
{
lean_del_object(v___x_568_);
lean_dec_ref(v___y_555_);
v___y_517_ = v___y_556_;
v___y_518_ = v___x_570_;
v___y_519_ = v_fileName_562_;
v___y_520_ = v_a_566_;
v___y_521_ = v___x_573_;
v___y_522_ = v___x_572_;
v___y_523_ = v___y_560_;
v_toCold_524_ = v___y_554_;
v___y_525_ = v___y_514_;
goto v___jp_516_;
}
else
{
uint8_t v___x_574_; 
lean_inc(v_a_566_);
v___x_574_ = l_Lean_MessageData_hasTag(v___y_555_, v_a_566_);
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
v___y_517_ = v___y_556_;
v___y_518_ = v___x_570_;
v___y_519_ = v_fileName_562_;
v___y_520_ = v_a_566_;
v___y_521_ = v___x_573_;
v___y_522_ = v___x_572_;
v___y_523_ = v___y_560_;
v_toCold_524_ = v___y_554_;
v___y_525_ = v___y_514_;
goto v___jp_516_;
}
}
}
}
v___jp_580_:
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_Syntax_getTailPos_x3f(v___y_585_, v___y_586_);
lean_dec(v___y_585_);
if (lean_obj_tag(v___x_588_) == 0)
{
lean_inc(v___y_587_);
v___y_554_ = v___y_581_;
v___y_555_ = v___y_582_;
v___y_556_ = v___y_584_;
v___y_557_ = v___y_581_;
v___y_558_ = v___y_587_;
v___y_559_ = v___y_583_;
v___y_560_ = v___y_586_;
v___y_561_ = v___y_587_;
goto v___jp_553_;
}
else
{
lean_object* v_val_589_; 
v_val_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_val_589_);
lean_dec_ref_known(v___x_588_, 1);
v___y_554_ = v___y_581_;
v___y_555_ = v___y_582_;
v___y_556_ = v___y_584_;
v___y_557_ = v___y_581_;
v___y_558_ = v___y_587_;
v___y_559_ = v___y_583_;
v___y_560_ = v___y_586_;
v___y_561_ = v_val_589_;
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
if (lean_obj_tag(v___x_599_) == 0)
{
lean_object* v___x_600_; 
v___x_600_ = lean_unsigned_to_nat(0u);
v___y_581_ = v_toCold_593_;
v___y_582_ = v___f_597_;
v___y_583_ = v_suppressElabErrors_595_;
v___y_584_ = v___y_592_;
v___y_585_ = v_ref_598_;
v___y_586_ = v___y_591_;
v___y_587_ = v___x_600_;
goto v___jp_580_;
}
else
{
lean_object* v_val_601_; 
v_val_601_ = lean_ctor_get(v___x_599_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v___x_599_, 1);
v___y_581_ = v_toCold_593_;
v___y_582_ = v___f_597_;
v___y_583_ = v_suppressElabErrors_595_;
v___y_584_ = v___y_592_;
v___y_585_ = v_ref_598_;
v___y_586_ = v___y_591_;
v___y_587_ = v_val_601_;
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
if (lean_obj_tag(v_x_681_) == 0)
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
size_t v_x_45609__boxed_703_; uint8_t v_res_704_; lean_object* v_r_705_; 
v_x_45609__boxed_703_ = lean_unbox_usize(v_x_701_);
lean_dec(v_x_701_);
v_res_704_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_700_, v_x_45609__boxed_703_, v_x_702_);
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
static double _init_l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0(void){
_start:
{
lean_object* v___x_715_; double v___x_716_; 
v___x_715_ = lean_unsigned_to_nat(0u);
v___x_716_ = lean_float_of_nat(v___x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(lean_object* v_cls_719_, lean_object* v_msg_720_, lean_object* v___y_721_, lean_object* v___y_722_){
_start:
{
lean_object* v_ref_724_; lean_object* v___x_725_; lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_771_; 
v_ref_724_ = lean_ctor_get(v___y_721_, 2);
v___x_725_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_720_, v___y_721_, v___y_722_);
v_a_726_ = lean_ctor_get(v___x_725_, 0);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_771_ == 0)
{
v___x_728_ = v___x_725_;
v_isShared_729_ = v_isSharedCheck_771_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_dec(v___x_725_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_771_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v_traceState_731_; lean_object* v_env_732_; lean_object* v_nextMacroScope_733_; lean_object* v_ngen_734_; lean_object* v_auxDeclNGen_735_; lean_object* v_cache_736_; lean_object* v_recordedDeps_737_; lean_object* v_messages_738_; lean_object* v_infoState_739_; lean_object* v_snapshotTasks_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_770_; 
v___x_730_ = lean_st_ref_take(v___y_722_);
v_traceState_731_ = lean_ctor_get(v___x_730_, 4);
v_env_732_ = lean_ctor_get(v___x_730_, 0);
v_nextMacroScope_733_ = lean_ctor_get(v___x_730_, 1);
v_ngen_734_ = lean_ctor_get(v___x_730_, 2);
v_auxDeclNGen_735_ = lean_ctor_get(v___x_730_, 3);
v_cache_736_ = lean_ctor_get(v___x_730_, 5);
v_recordedDeps_737_ = lean_ctor_get(v___x_730_, 6);
v_messages_738_ = lean_ctor_get(v___x_730_, 7);
v_infoState_739_ = lean_ctor_get(v___x_730_, 8);
v_snapshotTasks_740_ = lean_ctor_get(v___x_730_, 9);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_730_);
if (v_isSharedCheck_770_ == 0)
{
v___x_742_ = v___x_730_;
v_isShared_743_ = v_isSharedCheck_770_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_snapshotTasks_740_);
lean_inc(v_infoState_739_);
lean_inc(v_messages_738_);
lean_inc(v_recordedDeps_737_);
lean_inc(v_cache_736_);
lean_inc(v_traceState_731_);
lean_inc(v_auxDeclNGen_735_);
lean_inc(v_ngen_734_);
lean_inc(v_nextMacroScope_733_);
lean_inc(v_env_732_);
lean_dec(v___x_730_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_770_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
uint64_t v_tid_744_; lean_object* v_traces_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_769_; 
v_tid_744_ = lean_ctor_get_uint64(v_traceState_731_, sizeof(void*)*1);
v_traces_745_ = lean_ctor_get(v_traceState_731_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v_traceState_731_);
if (v_isSharedCheck_769_ == 0)
{
v___x_747_ = v_traceState_731_;
v_isShared_748_ = v_isSharedCheck_769_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_traces_745_);
lean_dec(v_traceState_731_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_769_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; lean_object* v___x_750_; double v___x_751_; uint8_t v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
v___x_749_ = lean_box(0);
v___x_750_ = lean_box(0);
v___x_751_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0, &l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0);
v___x_752_ = 0;
v___x_753_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_754_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_754_, 0, v_cls_719_);
lean_ctor_set(v___x_754_, 1, v___x_750_);
lean_ctor_set(v___x_754_, 2, v___x_753_);
lean_ctor_set_float(v___x_754_, sizeof(void*)*3, v___x_751_);
lean_ctor_set_float(v___x_754_, sizeof(void*)*3 + 8, v___x_751_);
lean_ctor_set_uint8(v___x_754_, sizeof(void*)*3 + 16, v___x_752_);
v___x_755_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__1));
v___x_756_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_756_, 0, v___x_754_);
lean_ctor_set(v___x_756_, 1, v_a_726_);
lean_ctor_set(v___x_756_, 2, v___x_755_);
lean_inc(v_ref_724_);
v___x_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_757_, 0, v_ref_724_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v___x_758_ = l_Lean_PersistentArray_push___redArg(v_traces_745_, v___x_757_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 0, v___x_758_);
v___x_760_ = v___x_747_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v___x_758_);
lean_ctor_set_uint64(v_reuseFailAlloc_768_, sizeof(void*)*1, v_tid_744_);
v___x_760_ = v_reuseFailAlloc_768_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_762_; 
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 4, v___x_760_);
v___x_762_ = v___x_742_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_env_732_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_nextMacroScope_733_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_ngen_734_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v_auxDeclNGen_735_);
lean_ctor_set(v_reuseFailAlloc_767_, 4, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_767_, 5, v_cache_736_);
lean_ctor_set(v_reuseFailAlloc_767_, 6, v_recordedDeps_737_);
lean_ctor_set(v_reuseFailAlloc_767_, 7, v_messages_738_);
lean_ctor_set(v_reuseFailAlloc_767_, 8, v_infoState_739_);
lean_ctor_set(v_reuseFailAlloc_767_, 9, v_snapshotTasks_740_);
v___x_762_ = v_reuseFailAlloc_767_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
lean_object* v___x_763_; lean_object* v___x_765_; 
v___x_763_ = lean_st_ref_put(v___y_722_, v___x_762_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_749_);
v___x_765_ = v___x_728_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_749_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___boxed(lean_object* v_cls_772_, lean_object* v_msg_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_772_, v_msg_773_, v___y_774_, v___y_775_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
return v_res_777_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
return v___x_779_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_780_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0);
v___x_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
return v___x_781_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_782_; 
v___x_782_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_782_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2);
v___x_784_ = lean_thunk_pure(v___x_783_);
return v___x_784_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4(void){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_785_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3);
v___x_786_ = lean_box(0);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_786_);
lean_ctor_set(v___x_787_, 1, v___x_785_);
return v___x_787_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5(void){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_788_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4);
v___x_789_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_788_);
return v___x_789_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9(void){
_start:
{
lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_794_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8));
v___x_795_ = l_Lean_stringToMessageData(v___x_794_);
return v___x_795_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_797_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10));
v___x_798_ = l_Lean_stringToMessageData(v___x_797_);
return v___x_798_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12(void){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_799_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_800_ = l_Lean_stringToMessageData(v___x_799_);
return v___x_800_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14(void){
_start:
{
lean_object* v_cls_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v_cls_803_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_804_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13));
v___x_805_ = l_Lean_Name_append(v___x_804_, v_cls_803_);
return v___x_805_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_807_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15));
v___x_808_ = l_Lean_stringToMessageData(v___x_807_);
return v___x_808_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_810_ = l_Lean_stringToMessageData(v___x_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_mod_815_, uint8_t v_isMeta_816_, lean_object* v_hint_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___x_837_; lean_object* v_env_838_; uint8_t v_isExporting_839_; lean_object* v_entry_840_; lean_object* v___x_841_; lean_object* v_env_842_; lean_object* v___x_843_; lean_object* v_toEnvExtension_844_; lean_object* v_addEntryFn_845_; lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v_state_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_926_; 
v___x_837_ = lean_st_ref_get(v___y_819_);
v_env_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc_ref(v_env_838_);
lean_dec(v___x_837_);
v_isExporting_839_ = lean_ctor_get_uint8(v_env_838_, sizeof(void*)*13);
lean_dec_ref(v_env_838_);
lean_inc(v_mod_815_);
v_entry_840_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_840_, 0, v_mod_815_);
lean_ctor_set_uint8(v_entry_840_, sizeof(void*)*1, v_isExporting_839_);
lean_ctor_set_uint8(v_entry_840_, sizeof(void*)*1 + 1, v_isMeta_816_);
v___x_841_ = lean_st_ref_get(v___y_819_);
v_env_842_ = lean_ctor_get(v___x_841_, 0);
lean_inc_ref(v_env_842_);
lean_dec(v___x_841_);
v___x_843_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_844_ = lean_ctor_get(v___x_843_, 0);
v_addEntryFn_845_ = lean_ctor_get(v___x_843_, 3);
v___x_846_ = lean_box(1);
v___x_847_ = lean_box(0);
v___x_848_ = 0;
v___x_849_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5);
v___x_850_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_849_, v_toEnvExtension_844_, v_env_842_, v___x_846_, v___x_847_, v___x_848_);
lean_dec_ref(v_env_842_);
v_state_851_ = lean_ctor_get(v___x_850_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_850_);
if (v_isSharedCheck_926_ == 0)
{
lean_object* v_unused_927_; 
v_unused_927_ = lean_ctor_get(v___x_850_, 0);
lean_dec(v_unused_927_);
v___x_853_ = v___x_850_;
v_isShared_854_ = v_isSharedCheck_926_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_state_851_);
lean_dec(v___x_850_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_926_;
goto v_resetjp_852_;
}
v___jp_821_:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_833_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1);
v___x_834_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_834_, 0, v___y_832_);
lean_ctor_set(v___x_834_, 1, v___y_831_);
lean_ctor_set(v___x_834_, 2, v___y_823_);
lean_ctor_set(v___x_834_, 3, v___y_826_);
lean_ctor_set(v___x_834_, 4, v___y_822_);
lean_ctor_set(v___x_834_, 5, v___x_833_);
lean_ctor_set(v___x_834_, 6, v___y_827_);
lean_ctor_set(v___x_834_, 7, v___y_824_);
lean_ctor_set(v___x_834_, 8, v___y_830_);
lean_ctor_set(v___x_834_, 9, v___y_825_);
v___x_835_ = lean_st_ref_put(v___y_828_, v___x_834_);
v___x_836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_836_, 0, v___y_829_);
return v___x_836_;
}
v_resetjp_852_:
{
lean_object* v_snd_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_924_; 
v_snd_855_ = lean_ctor_get(v_state_851_, 1);
v_isSharedCheck_924_ = !lean_is_exclusive(v_state_851_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; 
v_unused_925_ = lean_ctor_get(v_state_851_, 0);
lean_dec(v_unused_925_);
v___x_857_ = v_state_851_;
v_isShared_858_ = v_isSharedCheck_924_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_snd_855_);
lean_dec(v_state_851_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_924_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_859_; uint8_t v___x_860_; 
v___x_859_ = lean_thunk_get_own(v_snd_855_);
lean_dec(v_snd_855_);
v___x_860_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v___x_859_, v_entry_840_);
lean_dec(v___x_859_);
if (v___x_860_ == 0)
{
lean_object* v_toCold_861_; lean_object* v_options_862_; lean_object* v_inheritedTraceOptions_863_; uint8_t v_hasTrace_864_; lean_object* v___f_865_; uint8_t v___x_866_; lean_object* v___y_868_; 
v_toCold_861_ = lean_ctor_get(v___y_818_, 0);
v_options_862_ = lean_ctor_get(v_toCold_861_, 2);
v_inheritedTraceOptions_863_ = lean_ctor_get(v_toCold_861_, 11);
v_hasTrace_864_ = lean_ctor_get_uint8(v_options_862_, sizeof(void*)*1);
lean_inc(v_addEntryFn_845_);
v___f_865_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_865_, 0, v_addEntryFn_845_);
lean_closure_set(v___f_865_, 1, v_entry_840_);
v___x_866_ = 1;
if (v_hasTrace_864_ == 0)
{
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
lean_dec(v_hint_817_);
lean_dec(v_mod_815_);
v___y_868_ = v___y_819_;
goto v___jp_867_;
}
else
{
lean_object* v_cls_885_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___x_909_; uint8_t v___x_910_; 
v_cls_885_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_909_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14);
v___x_910_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_863_, v_options_862_, v___x_909_);
if (v___x_910_ == 0)
{
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
lean_dec(v_hint_817_);
lean_dec(v_mod_815_);
v___y_868_ = v___y_819_;
goto v___jp_867_;
}
else
{
lean_object* v___x_911_; lean_object* v___y_913_; 
v___x_911_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16);
if (v_isExporting_839_ == 0)
{
lean_object* v___x_920_; 
v___x_920_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__20));
v___y_913_ = v___x_920_;
goto v___jp_912_;
}
else
{
lean_object* v___x_921_; 
v___x_921_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__21));
v___y_913_ = v___x_921_;
goto v___jp_912_;
}
v___jp_912_:
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
lean_inc_ref(v___y_913_);
v___x_914_ = l_Lean_stringToMessageData(v___y_913_);
v___x_915_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_911_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17);
v___x_917_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_915_);
lean_ctor_set(v___x_917_, 1, v___x_916_);
if (v_isMeta_816_ == 0)
{
lean_object* v___x_918_; 
v___x_918_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18));
v___y_894_ = v___x_917_;
v___y_895_ = v___x_918_;
goto v___jp_893_;
}
else
{
lean_object* v___x_919_; 
v___x_919_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__19));
v___y_894_ = v___x_917_;
v___y_895_ = v___x_919_;
goto v___jp_893_;
}
}
}
v___jp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_858_ == 0)
{
lean_ctor_set_tag(v___x_857_, 7);
lean_ctor_set(v___x_857_, 1, v___y_888_);
lean_ctor_set(v___x_857_, 0, v___y_887_);
v___x_890_ = v___x_857_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___y_887_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v___y_888_);
v___x_890_ = v_reuseFailAlloc_892_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_891_; 
v___x_891_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_885_, v___x_890_, v___y_818_, v___y_819_);
if (lean_obj_tag(v___x_891_) == 0)
{
lean_dec_ref_known(v___x_891_, 1);
v___y_868_ = v___y_819_;
goto v___jp_867_;
}
else
{
lean_dec_ref(v___f_865_);
return v___x_891_;
}
}
}
v___jp_893_:
{
lean_object* v___x_896_; lean_object* v___x_898_; 
lean_inc_ref(v___y_895_);
v___x_896_ = l_Lean_stringToMessageData(v___y_895_);
if (v_isShared_854_ == 0)
{
lean_ctor_set_tag(v___x_853_, 7);
lean_ctor_set(v___x_853_, 1, v___x_896_);
lean_ctor_set(v___x_853_, 0, v___y_894_);
v___x_898_ = v___x_853_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v___y_894_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v___x_896_);
v___x_898_ = v_reuseFailAlloc_908_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; uint8_t v___x_903_; 
v___x_899_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v___x_900_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = l_Lean_MessageData_ofName(v_mod_815_);
v___x_902_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___x_903_ = l_Lean_Name_isAnonymous(v_hint_817_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_904_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11);
v___x_905_ = l_Lean_MessageData_ofName(v_hint_817_);
v___x_906_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_904_);
lean_ctor_set(v___x_906_, 1, v___x_905_);
v___y_887_ = v___x_902_;
v___y_888_ = v___x_906_;
goto v___jp_886_;
}
else
{
lean_object* v___x_907_; 
lean_dec(v_hint_817_);
v___x_907_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12);
v___y_887_ = v___x_902_;
v___y_888_ = v___x_907_;
goto v___jp_886_;
}
}
}
}
v___jp_867_:
{
lean_object* v___x_869_; lean_object* v_env_870_; lean_object* v_nextMacroScope_871_; lean_object* v_ngen_872_; lean_object* v_auxDeclNGen_873_; lean_object* v_traceState_874_; lean_object* v_recordedDeps_875_; lean_object* v_messages_876_; lean_object* v_infoState_877_; lean_object* v_snapshotTasks_878_; lean_object* v_asyncMode_879_; uint8_t v_logWrites_880_; lean_object* v___x_881_; 
v___x_869_ = lean_st_ref_take(v___y_868_);
v_env_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc_ref(v_env_870_);
v_nextMacroScope_871_ = lean_ctor_get(v___x_869_, 1);
lean_inc(v_nextMacroScope_871_);
v_ngen_872_ = lean_ctor_get(v___x_869_, 2);
lean_inc_ref(v_ngen_872_);
v_auxDeclNGen_873_ = lean_ctor_get(v___x_869_, 3);
lean_inc_ref(v_auxDeclNGen_873_);
v_traceState_874_ = lean_ctor_get(v___x_869_, 4);
lean_inc_ref(v_traceState_874_);
v_recordedDeps_875_ = lean_ctor_get(v___x_869_, 6);
lean_inc_ref(v_recordedDeps_875_);
v_messages_876_ = lean_ctor_get(v___x_869_, 7);
lean_inc_ref(v_messages_876_);
v_infoState_877_ = lean_ctor_get(v___x_869_, 8);
lean_inc_ref(v_infoState_877_);
v_snapshotTasks_878_ = lean_ctor_get(v___x_869_, 9);
lean_inc_ref(v_snapshotTasks_878_);
lean_dec(v___x_869_);
v_asyncMode_879_ = lean_ctor_get(v_toEnvExtension_844_, 2);
v_logWrites_880_ = lean_ctor_get_uint8(v_toEnvExtension_844_, sizeof(void*)*6);
v___x_881_ = lean_box(0);
if (v_logWrites_880_ == 0)
{
lean_object* v___x_882_; 
lean_inc_ref(v_toEnvExtension_844_);
v___x_882_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_844_, v_env_870_, v___f_865_, v_asyncMode_879_, v___x_847_, v___x_866_);
v___y_822_ = v_traceState_874_;
v___y_823_ = v_ngen_872_;
v___y_824_ = v_messages_876_;
v___y_825_ = v_snapshotTasks_878_;
v___y_826_ = v_auxDeclNGen_873_;
v___y_827_ = v_recordedDeps_875_;
v___y_828_ = v___y_868_;
v___y_829_ = v___x_881_;
v___y_830_ = v_infoState_877_;
v___y_831_ = v_nextMacroScope_871_;
v___y_832_ = v___x_882_;
goto v___jp_821_;
}
else
{
lean_object* v___x_883_; lean_object* v___x_884_; 
lean_inc_ref_n(v_toEnvExtension_844_, 2);
v___x_883_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_844_, v_env_870_);
lean_dec_ref(v_env_870_);
v___x_884_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_844_, v___x_883_, v___f_865_, v_asyncMode_879_, v___x_847_, v___x_866_);
v___y_822_ = v_traceState_874_;
v___y_823_ = v_ngen_872_;
v___y_824_ = v_messages_876_;
v___y_825_ = v_snapshotTasks_878_;
v___y_826_ = v_auxDeclNGen_873_;
v___y_827_ = v_recordedDeps_875_;
v___y_828_ = v___y_868_;
v___y_829_ = v___x_881_;
v___y_830_ = v_infoState_877_;
v___y_831_ = v_nextMacroScope_871_;
v___y_832_ = v___x_884_;
goto v___jp_821_;
}
}
}
else
{
lean_object* v___x_922_; lean_object* v___x_923_; 
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
lean_dec_ref_known(v_entry_840_, 1);
lean_dec(v_hint_817_);
lean_dec(v_mod_815_);
v___x_922_ = lean_box(0);
v___x_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
return v___x_923_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_mod_928_, lean_object* v_isMeta_929_, lean_object* v_hint_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
uint8_t v_isMeta_boxed_934_; lean_object* v_res_935_; 
v_isMeta_boxed_934_ = lean_unbox(v_isMeta_929_);
v_res_935_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_mod_928_, v_isMeta_boxed_934_, v_hint_930_, v___y_931_, v___y_932_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object* v___x_936_, lean_object* v_declName_937_, lean_object* v_as_938_, size_t v_sz_939_, size_t v_i_940_, lean_object* v_b_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
uint8_t v___x_945_; 
v___x_945_ = lean_usize_dec_lt(v_i_940_, v_sz_939_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; 
lean_dec(v_declName_937_);
v___x_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_946_, 0, v_b_941_);
return v___x_946_;
}
else
{
lean_object* v___x_947_; lean_object* v_modules_948_; lean_object* v___x_949_; lean_object* v_a_950_; lean_object* v___x_951_; lean_object* v_toImport_952_; lean_object* v_module_953_; lean_object* v___x_954_; uint8_t v___x_955_; lean_object* v___x_956_; 
v___x_947_ = l_Lean_Environment_header(v___x_936_);
v_modules_948_ = lean_ctor_get(v___x_947_, 3);
lean_inc_ref(v_modules_948_);
lean_dec_ref(v___x_947_);
v___x_949_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_950_ = lean_array_uget_borrowed(v_as_938_, v_i_940_);
v___x_951_ = lean_array_get(v___x_949_, v_modules_948_, v_a_950_);
lean_dec_ref(v_modules_948_);
v_toImport_952_ = lean_ctor_get(v___x_951_, 0);
lean_inc_ref(v_toImport_952_);
lean_dec(v___x_951_);
v_module_953_ = lean_ctor_get(v_toImport_952_, 0);
lean_inc(v_module_953_);
lean_dec_ref(v_toImport_952_);
v___x_954_ = lean_box(0);
v___x_955_ = 0;
lean_inc(v_declName_937_);
v___x_956_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_953_, v___x_955_, v_declName_937_, v___y_942_, v___y_943_);
if (lean_obj_tag(v___x_956_) == 0)
{
size_t v___x_957_; size_t v___x_958_; 
lean_dec_ref_known(v___x_956_, 1);
v___x_957_ = ((size_t)1ULL);
v___x_958_ = lean_usize_add(v_i_940_, v___x_957_);
v_i_940_ = v___x_958_;
v_b_941_ = v___x_954_;
goto _start;
}
else
{
lean_dec(v_declName_937_);
return v___x_956_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5___boxed(lean_object* v___x_960_, lean_object* v_declName_961_, lean_object* v_as_962_, lean_object* v_sz_963_, lean_object* v_i_964_, lean_object* v_b_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
size_t v_sz_boxed_969_; size_t v_i_boxed_970_; lean_object* v_res_971_; 
v_sz_boxed_969_ = lean_unbox_usize(v_sz_963_);
lean_dec(v_sz_963_);
v_i_boxed_970_ = lean_unbox_usize(v_i_964_);
lean_dec(v_i_964_);
v_res_971_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v___x_960_, v_declName_961_, v_as_962_, v_sz_boxed_969_, v_i_boxed_970_, v_b_965_, v___y_966_, v___y_967_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec_ref(v_as_962_);
lean_dec_ref(v___x_960_);
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(lean_object* v_a_972_, lean_object* v_x_973_){
_start:
{
if (lean_obj_tag(v_x_973_) == 0)
{
lean_object* v___x_974_; 
v___x_974_ = lean_box(0);
return v___x_974_;
}
else
{
lean_object* v_key_975_; lean_object* v_value_976_; lean_object* v_tail_977_; uint8_t v___x_978_; 
v_key_975_ = lean_ctor_get(v_x_973_, 0);
v_value_976_ = lean_ctor_get(v_x_973_, 1);
v_tail_977_ = lean_ctor_get(v_x_973_, 2);
v___x_978_ = lean_name_eq(v_key_975_, v_a_972_);
if (v___x_978_ == 0)
{
v_x_973_ = v_tail_977_;
goto _start;
}
else
{
lean_object* v___x_980_; 
lean_inc(v_value_976_);
v___x_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_980_, 0, v_value_976_);
return v___x_980_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg___boxed(lean_object* v_a_981_, lean_object* v_x_982_){
_start:
{
lean_object* v_res_983_; 
v_res_983_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_981_, v_x_982_);
lean_dec(v_x_982_);
lean_dec(v_a_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object* v_m_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_buckets_986_; lean_object* v___x_987_; uint64_t v___y_989_; 
v_buckets_986_ = lean_ctor_get(v_m_984_, 1);
v___x_987_ = lean_array_get_size(v_buckets_986_);
if (lean_obj_tag(v_a_985_) == 0)
{
uint64_t v___x_1003_; 
v___x_1003_ = 1723ULL;
v___y_989_ = v___x_1003_;
goto v___jp_988_;
}
else
{
uint64_t v_hash_1004_; 
v_hash_1004_ = lean_ctor_get_uint64(v_a_985_, sizeof(void*)*2);
v___y_989_ = v_hash_1004_;
goto v___jp_988_;
}
v___jp_988_:
{
uint64_t v___x_990_; uint64_t v___x_991_; uint64_t v_fold_992_; uint64_t v___x_993_; uint64_t v___x_994_; uint64_t v___x_995_; size_t v___x_996_; size_t v___x_997_; size_t v___x_998_; size_t v___x_999_; size_t v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_990_ = 32ULL;
v___x_991_ = lean_uint64_shift_right(v___y_989_, v___x_990_);
v_fold_992_ = lean_uint64_xor(v___y_989_, v___x_991_);
v___x_993_ = 16ULL;
v___x_994_ = lean_uint64_shift_right(v_fold_992_, v___x_993_);
v___x_995_ = lean_uint64_xor(v_fold_992_, v___x_994_);
v___x_996_ = lean_uint64_to_usize(v___x_995_);
v___x_997_ = lean_usize_of_nat(v___x_987_);
v___x_998_ = ((size_t)1ULL);
v___x_999_ = lean_usize_sub(v___x_997_, v___x_998_);
v___x_1000_ = lean_usize_land(v___x_996_, v___x_999_);
v___x_1001_ = lean_array_uget_borrowed(v_buckets_986_, v___x_1000_);
v___x_1002_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_985_, v___x_1001_);
return v___x_1002_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object* v_m_1005_, lean_object* v_a_1006_){
_start:
{
lean_object* v_res_1007_; 
v_res_1007_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_1005_, v_a_1006_);
lean_dec(v_a_1006_);
lean_dec_ref(v_m_1005_);
return v_res_1007_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0(void){
_start:
{
lean_object* v___x_1008_; 
v___x_1008_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1008_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0);
v___x_1010_ = lean_thunk_pure(v___x_1009_);
return v___x_1010_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2(void){
_start:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1011_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1);
v___x_1012_ = lean_box(0);
v___x_1013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v___x_1011_);
return v___x_1013_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3(void){
_start:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1014_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2);
v___x_1015_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object* v_declName_1018_, uint8_t v_isMeta_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v___x_1023_; lean_object* v_env_1027_; lean_object* v___y_1029_; lean_object* v___x_1042_; 
v___x_1023_ = lean_st_ref_get(v___y_1021_);
v_env_1027_ = lean_ctor_get(v___x_1023_, 0);
lean_inc_ref(v_env_1027_);
lean_dec(v___x_1023_);
v___x_1042_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1027_, v_declName_1018_);
if (lean_obj_tag(v___x_1042_) == 0)
{
lean_dec_ref(v_env_1027_);
lean_dec(v_declName_1018_);
goto v___jp_1024_;
}
else
{
lean_object* v_val_1043_; lean_object* v___x_1044_; lean_object* v_modules_1045_; lean_object* v___x_1046_; uint8_t v___x_1047_; 
v_val_1043_ = lean_ctor_get(v___x_1042_, 0);
lean_inc(v_val_1043_);
lean_dec_ref_known(v___x_1042_, 1);
v___x_1044_ = l_Lean_Environment_header(v_env_1027_);
v_modules_1045_ = lean_ctor_get(v___x_1044_, 3);
lean_inc_ref(v_modules_1045_);
lean_dec_ref(v___x_1044_);
v___x_1046_ = lean_array_get_size(v_modules_1045_);
v___x_1047_ = lean_nat_dec_lt(v_val_1043_, v___x_1046_);
if (v___x_1047_ == 0)
{
lean_dec_ref(v_modules_1045_);
lean_dec(v_val_1043_);
lean_dec_ref(v_env_1027_);
lean_dec(v_declName_1018_);
goto v___jp_1024_;
}
else
{
lean_object* v___x_1048_; lean_object* v___x_1049_; uint8_t v___y_1051_; 
v___x_1048_ = lean_array_fget(v_modules_1045_, v_val_1043_);
lean_dec(v_val_1043_);
lean_dec_ref(v_modules_1045_);
v___x_1049_ = lean_st_ref_get(v___y_1021_);
if (v_isMeta_1019_ == 0)
{
lean_dec(v___x_1049_);
v___y_1051_ = v_isMeta_1019_;
goto v___jp_1050_;
}
else
{
lean_object* v_env_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v_env_1068_ = lean_ctor_get(v___x_1049_, 0);
lean_inc_ref(v_env_1068_);
lean_dec(v___x_1049_);
v___x_1069_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1068_, v_declName_1018_);
lean_inc(v_declName_1018_);
v___x_1070_ = l_Lean_isMarkedMeta(v_env_1068_, v_declName_1018_, v___x_1069_);
lean_dec(v___x_1069_);
lean_dec_ref(v_env_1068_);
if (v___x_1070_ == 0)
{
v___y_1051_ = v_isMeta_1019_;
goto v___jp_1050_;
}
else
{
uint8_t v___x_1071_; 
v___x_1071_ = 0;
v___y_1051_ = v___x_1071_;
goto v___jp_1050_;
}
}
v___jp_1050_:
{
lean_object* v_toImport_1052_; lean_object* v_module_1053_; lean_object* v___x_1054_; 
v_toImport_1052_ = lean_ctor_get(v___x_1048_, 0);
lean_inc_ref(v_toImport_1052_);
lean_dec(v___x_1048_);
v_module_1053_ = lean_ctor_get(v_toImport_1052_, 0);
lean_inc(v_module_1053_);
lean_dec_ref(v_toImport_1052_);
lean_inc(v_declName_1018_);
v___x_1054_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_1053_, v___y_1051_, v_declName_1018_, v___y_1020_, v___y_1021_);
if (lean_obj_tag(v___x_1054_) == 0)
{
lean_object* v___x_1055_; lean_object* v_toEnvExtension_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v_state_1062_; lean_object* v_snd_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
lean_dec_ref_known(v___x_1054_, 1);
v___x_1055_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1056_ = lean_ctor_get(v___x_1055_, 0);
v___x_1057_ = lean_box(1);
v___x_1058_ = lean_box(0);
v___x_1059_ = 0;
v___x_1060_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3);
v___x_1061_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1060_, v_toEnvExtension_1056_, v_env_1027_, v___x_1057_, v___x_1058_, v___x_1059_);
v_state_1062_ = lean_ctor_get(v___x_1061_, 1);
lean_inc(v_state_1062_);
lean_dec(v___x_1061_);
v_snd_1063_ = lean_ctor_get(v_state_1062_, 1);
lean_inc(v_snd_1063_);
lean_dec(v_state_1062_);
v___x_1064_ = lean_thunk_get_own(v_snd_1063_);
lean_dec(v_snd_1063_);
v___x_1065_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v___x_1064_, v_declName_1018_);
lean_dec(v___x_1064_);
if (lean_obj_tag(v___x_1065_) == 0)
{
lean_object* v___x_1066_; 
v___x_1066_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__4));
v___y_1029_ = v___x_1066_;
goto v___jp_1028_;
}
else
{
lean_object* v_val_1067_; 
v_val_1067_ = lean_ctor_get(v___x_1065_, 0);
lean_inc(v_val_1067_);
lean_dec_ref_known(v___x_1065_, 1);
v___y_1029_ = v_val_1067_;
goto v___jp_1028_;
}
}
else
{
lean_dec_ref(v_env_1027_);
lean_dec(v_declName_1018_);
return v___x_1054_;
}
}
}
}
v___jp_1024_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1025_ = lean_box(0);
v___x_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
return v___x_1026_;
}
v___jp_1028_:
{
lean_object* v___x_1030_; size_t v_sz_1031_; size_t v___x_1032_; lean_object* v___x_1033_; 
v___x_1030_ = lean_box(0);
v_sz_1031_ = lean_array_size(v___y_1029_);
v___x_1032_ = ((size_t)0ULL);
v___x_1033_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v_env_1027_, v_declName_1018_, v___y_1029_, v_sz_1031_, v___x_1032_, v___x_1030_, v___y_1020_, v___y_1021_);
lean_dec_ref(v___y_1029_);
lean_dec_ref(v_env_1027_);
if (lean_obj_tag(v___x_1033_) == 0)
{
lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1040_; 
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_1033_);
if (v_isSharedCheck_1040_ == 0)
{
lean_object* v_unused_1041_; 
v_unused_1041_ = lean_ctor_get(v___x_1033_, 0);
lean_dec(v_unused_1041_);
v___x_1035_ = v___x_1033_;
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
else
{
lean_dec(v___x_1033_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1038_; 
if (v_isShared_1036_ == 0)
{
lean_ctor_set(v___x_1035_, 0, v___x_1030_);
v___x_1038_ = v___x_1035_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1030_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
else
{
return v___x_1033_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object* v_declName_1072_, lean_object* v_isMeta_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
uint8_t v_isMeta_boxed_1077_; lean_object* v_res_1078_; 
v_isMeta_boxed_1077_ = lean_unbox(v_isMeta_1073_);
v_res_1078_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_declName_1072_, v_isMeta_boxed_1077_, v___y_1074_, v___y_1075_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1078_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1080_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(lean_object* v_o_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v___x_1084_; lean_object* v_env_1085_; lean_object* v___x_1086_; lean_object* v_toEnvExtension_1087_; lean_object* v_asyncMode_1088_; lean_object* v___x_1089_; uint8_t v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v_state_1093_; lean_object* v_merged_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1102_; 
v___x_1084_ = lean_st_ref_get(v___y_1082_);
v_env_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc_ref(v_env_1085_);
lean_dec(v___x_1084_);
v___x_1086_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1087_ = lean_ctor_get(v___x_1086_, 0);
v_asyncMode_1088_ = lean_ctor_get(v_toEnvExtension_1087_, 2);
v___x_1089_ = lean_box(0);
v___x_1090_ = 0;
v___x_1091_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0);
v___x_1092_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1091_, v_toEnvExtension_1087_, v_env_1085_, v_asyncMode_1088_, v___x_1089_, v___x_1090_);
lean_dec_ref(v_env_1085_);
v_state_1093_ = lean_ctor_get(v___x_1092_, 1);
lean_inc(v_state_1093_);
lean_dec(v___x_1092_);
v_merged_1094_ = lean_ctor_get(v_state_1093_, 0);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_state_1093_);
if (v_isSharedCheck_1102_ == 0)
{
lean_object* v_unused_1103_; 
v_unused_1103_ = lean_ctor_get(v_state_1093_, 1);
lean_dec(v_unused_1103_);
v___x_1096_ = v_state_1093_;
v_isShared_1097_ = v_isSharedCheck_1102_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_merged_1094_);
lean_dec(v_state_1093_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1102_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___x_1099_; 
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 1, v_merged_1094_);
lean_ctor_set(v___x_1096_, 0, v_o_1081_);
v___x_1099_ = v___x_1096_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v_o_1081_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_merged_1094_);
v___x_1099_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
return v___x_1100_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___boxed(lean_object* v_o_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_1104_, v___y_1105_);
lean_dec(v___y_1105_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object* v___y_1108_, lean_object* v___y_1109_){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1111_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1108_);
v___x_1112_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v___x_1111_, v___y_1109_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_1113_, v___y_1114_);
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
return v_res_1116_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_1118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1118_, 0, v___x_1117_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object* v___dummy_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
lean_object* v_ref_1127_; lean_object* v___x_1128_; lean_object* v_a_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1137_; 
v_ref_1127_ = lean_ctor_get(v___y_1124_, 2);
v___x_1128_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_1123_, v___y_1124_, v___y_1125_);
v_a_1129_ = lean_ctor_get(v___x_1128_, 0);
v_isSharedCheck_1137_ = !lean_is_exclusive(v___x_1128_);
if (v_isSharedCheck_1137_ == 0)
{
v___x_1131_ = v___x_1128_;
v_isShared_1132_ = v_isSharedCheck_1137_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_a_1129_);
lean_dec(v___x_1128_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1137_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1133_; lean_object* v___x_1135_; 
lean_inc(v_ref_1127_);
v___x_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1133_, 0, v_ref_1127_);
lean_ctor_set(v___x_1133_, 1, v_a_1129_);
if (v_isShared_1132_ == 0)
{
lean_ctor_set_tag(v___x_1131_, 1);
lean_ctor_set(v___x_1131_, 0, v___x_1133_);
v___x_1135_ = v___x_1131_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v___x_1133_);
v___x_1135_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
return v___x_1135_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_1138_, v___y_1139_, v___y_1140_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(lean_object* v_opt_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v___x_1146_; uint8_t v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1146_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1144_);
v___x_1147_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1146_, v_opt_1143_);
lean_dec_ref(v___x_1146_);
v___x_1148_ = lean_box(v___x_1147_);
v___x_1149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
v___x_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg___boxed(lean_object* v_opt_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v_opt_1151_, v___y_1152_);
lean_dec_ref(v___y_1152_);
lean_dec_ref(v_opt_1151_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(lean_object* v_msgData_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v___x_1161_; lean_object* v_env_1162_; uint8_t v___x_1163_; lean_object* v_env_1164_; lean_object* v___x_1165_; lean_object* v_toCold_1166_; lean_object* v_mctx_1167_; lean_object* v_lctx_1168_; lean_object* v_options_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1161_ = lean_st_ref_get(v___y_1159_);
v_env_1162_ = lean_ctor_get(v___x_1161_, 0);
lean_inc_ref(v_env_1162_);
lean_dec(v___x_1161_);
v___x_1163_ = 0;
v_env_1164_ = l_Lean_Environment_setRecordingDeps(v_env_1162_, v___x_1163_);
v___x_1165_ = lean_st_ref_get(v___y_1157_);
v_toCold_1166_ = lean_ctor_get(v___y_1158_, 0);
v_mctx_1167_ = lean_ctor_get(v___x_1165_, 0);
lean_inc_ref(v_mctx_1167_);
lean_dec(v___x_1165_);
v_lctx_1168_ = lean_ctor_get(v___y_1156_, 2);
v_options_1169_ = lean_ctor_get(v_toCold_1166_, 2);
lean_inc_ref(v_options_1169_);
lean_inc_ref(v_lctx_1168_);
v___x_1170_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1170_, 0, v_env_1164_);
lean_ctor_set(v___x_1170_, 1, v_mctx_1167_);
lean_ctor_set(v___x_1170_, 2, v_lctx_1168_);
lean_ctor_set(v___x_1170_, 3, v_options_1169_);
v___x_1171_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v_msgData_1155_);
v___x_1172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53___boxed(lean_object* v_msgData_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v_res_1179_; 
v_res_1179_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v_msgData_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(lean_object* v_ref_1182_, lean_object* v_msgData_1183_, uint8_t v_severity_1184_, uint8_t v_isSilent_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_a_1192_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1198_; lean_object* v___y_1199_; uint8_t v___y_1200_; uint8_t v___y_1201_; lean_object* v___y_1202_; lean_object* v_toCold_1203_; lean_object* v___y_1204_; lean_object* v___y_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; uint8_t v___y_1237_; lean_object* v___y_1238_; lean_object* v___y_1239_; uint8_t v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; uint8_t v___y_1262_; uint8_t v___y_1263_; lean_object* v___y_1264_; uint8_t v___y_1268_; uint8_t v___y_1269_; uint8_t v___x_1279_; uint8_t v___y_1281_; uint8_t v___x_1287_; 
v___x_1279_ = 2;
v___x_1287_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1184_, v___x_1279_);
if (v___x_1287_ == 0)
{
v___y_1281_ = v___x_1287_;
goto v___jp_1280_;
}
else
{
uint8_t v___x_1288_; 
lean_inc_ref(v_msgData_1183_);
v___x_1288_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1183_);
if (v___x_1288_ == 0)
{
v___y_1281_ = v___x_1288_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
lean_dec_ref(v_msgData_1183_);
v___x_1289_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0));
v___x_1290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1289_);
return v___x_1290_;
}
}
v___jp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1193_, 0, v_a_1192_);
v___x_1194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
return v___x_1194_;
}
v___jp_1195_:
{
lean_object* v_currNamespace_1205_; lean_object* v_openDecls_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v_env_1211_; lean_object* v_nextMacroScope_1212_; lean_object* v_ngen_1213_; lean_object* v_auxDeclNGen_1214_; lean_object* v_traceState_1215_; lean_object* v_cache_1216_; lean_object* v_recordedDeps_1217_; lean_object* v_messages_1218_; lean_object* v_infoState_1219_; lean_object* v_snapshotTasks_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1230_; 
v_currNamespace_1205_ = lean_ctor_get(v_toCold_1203_, 4);
v_openDecls_1206_ = lean_ctor_get(v_toCold_1203_, 5);
lean_inc(v_openDecls_1206_);
lean_inc(v_currNamespace_1205_);
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v_currNamespace_1205_);
lean_ctor_set(v___x_1207_, 1, v_openDecls_1206_);
v___x_1208_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
lean_ctor_set(v___x_1208_, 1, v___y_1198_);
lean_inc_ref(v___y_1199_);
lean_inc_ref(v___y_1202_);
v___x_1209_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1209_, 0, v___y_1202_);
lean_ctor_set(v___x_1209_, 1, v___y_1197_);
lean_ctor_set(v___x_1209_, 2, v___y_1196_);
lean_ctor_set(v___x_1209_, 3, v___y_1199_);
lean_ctor_set(v___x_1209_, 4, v___x_1208_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*5, v___y_1201_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*5 + 1, v___y_1200_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*5 + 2, v_isSilent_1185_);
v___x_1210_ = lean_st_ref_take(v___y_1204_);
v_env_1211_ = lean_ctor_get(v___x_1210_, 0);
v_nextMacroScope_1212_ = lean_ctor_get(v___x_1210_, 1);
v_ngen_1213_ = lean_ctor_get(v___x_1210_, 2);
v_auxDeclNGen_1214_ = lean_ctor_get(v___x_1210_, 3);
v_traceState_1215_ = lean_ctor_get(v___x_1210_, 4);
v_cache_1216_ = lean_ctor_get(v___x_1210_, 5);
v_recordedDeps_1217_ = lean_ctor_get(v___x_1210_, 6);
v_messages_1218_ = lean_ctor_get(v___x_1210_, 7);
v_infoState_1219_ = lean_ctor_get(v___x_1210_, 8);
v_snapshotTasks_1220_ = lean_ctor_get(v___x_1210_, 9);
v_isSharedCheck_1230_ = !lean_is_exclusive(v___x_1210_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1222_ = v___x_1210_;
v_isShared_1223_ = v_isSharedCheck_1230_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_snapshotTasks_1220_);
lean_inc(v_infoState_1219_);
lean_inc(v_messages_1218_);
lean_inc(v_recordedDeps_1217_);
lean_inc(v_cache_1216_);
lean_inc(v_traceState_1215_);
lean_inc(v_auxDeclNGen_1214_);
lean_inc(v_ngen_1213_);
lean_inc(v_nextMacroScope_1212_);
lean_inc(v_env_1211_);
lean_dec(v___x_1210_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1230_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1224_ = lean_box(0);
v___x_1225_ = l_Lean_MessageLog_add(v___x_1209_, v_messages_1218_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 7, v___x_1225_);
v___x_1227_ = v___x_1222_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v_env_1211_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_nextMacroScope_1212_);
lean_ctor_set(v_reuseFailAlloc_1229_, 2, v_ngen_1213_);
lean_ctor_set(v_reuseFailAlloc_1229_, 3, v_auxDeclNGen_1214_);
lean_ctor_set(v_reuseFailAlloc_1229_, 4, v_traceState_1215_);
lean_ctor_set(v_reuseFailAlloc_1229_, 5, v_cache_1216_);
lean_ctor_set(v_reuseFailAlloc_1229_, 6, v_recordedDeps_1217_);
lean_ctor_set(v_reuseFailAlloc_1229_, 7, v___x_1225_);
lean_ctor_set(v_reuseFailAlloc_1229_, 8, v_infoState_1219_);
lean_ctor_set(v_reuseFailAlloc_1229_, 9, v_snapshotTasks_1220_);
v___x_1227_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v___x_1228_; 
v___x_1228_ = lean_st_ref_put(v___y_1204_, v___x_1227_);
v_a_1192_ = v___x_1224_;
goto v___jp_1191_;
}
}
}
v___jp_1231_:
{
lean_object* v_fileName_1240_; lean_object* v_fileMap_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1256_; 
v_fileName_1240_ = lean_ctor_get(v___y_1238_, 0);
v_fileMap_1241_ = lean_ctor_get(v___y_1238_, 1);
v___x_1242_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1183_);
v___x_1243_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v___x_1242_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v_a_1244_ = lean_ctor_get(v___x_1243_, 0);
v_isSharedCheck_1256_ = !lean_is_exclusive(v___x_1243_);
if (v_isSharedCheck_1256_ == 0)
{
v___x_1246_ = v___x_1243_;
v_isShared_1247_ = v_isSharedCheck_1256_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v___x_1243_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1256_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1251_; 
lean_inc_ref_n(v_fileMap_1241_, 2);
v___x_1248_ = l_Lean_FileMap_toPosition(v_fileMap_1241_, v___y_1235_);
lean_dec(v___y_1235_);
v___x_1249_ = l_Lean_FileMap_toPosition(v_fileMap_1241_, v___y_1239_);
lean_dec(v___y_1239_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set_tag(v___x_1246_, 1);
lean_ctor_set(v___x_1246_, 0, v___x_1249_);
v___x_1251_ = v___x_1246_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v___x_1249_);
v___x_1251_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
lean_object* v___x_1252_; 
v___x_1252_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_1234_ == 0)
{
lean_dec_ref(v___y_1232_);
v___y_1196_ = v___x_1251_;
v___y_1197_ = v___x_1248_;
v___y_1198_ = v_a_1244_;
v___y_1199_ = v___x_1252_;
v___y_1200_ = v___y_1237_;
v___y_1201_ = v___y_1236_;
v___y_1202_ = v_fileName_1240_;
v_toCold_1203_ = v___y_1233_;
v___y_1204_ = v___y_1189_;
goto v___jp_1195_;
}
else
{
uint8_t v___x_1253_; 
lean_inc(v_a_1244_);
v___x_1253_ = l_Lean_MessageData_hasTag(v___y_1232_, v_a_1244_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; 
lean_dec_ref(v___x_1251_);
lean_dec_ref(v___x_1248_);
lean_dec(v_a_1244_);
v___x_1254_ = lean_box(0);
v_a_1192_ = v___x_1254_;
goto v___jp_1191_;
}
else
{
v___y_1196_ = v___x_1251_;
v___y_1197_ = v___x_1248_;
v___y_1198_ = v_a_1244_;
v___y_1199_ = v___x_1252_;
v___y_1200_ = v___y_1237_;
v___y_1201_ = v___y_1236_;
v___y_1202_ = v_fileName_1240_;
v_toCold_1203_ = v___y_1233_;
v___y_1204_ = v___y_1189_;
goto v___jp_1195_;
}
}
}
}
}
v___jp_1257_:
{
lean_object* v___x_1265_; 
v___x_1265_ = l_Lean_Syntax_getTailPos_x3f(v___y_1261_, v___y_1263_);
lean_dec(v___y_1261_);
if (lean_obj_tag(v___x_1265_) == 0)
{
lean_inc(v___y_1264_);
v___y_1232_ = v___y_1259_;
v___y_1233_ = v___y_1260_;
v___y_1234_ = v___y_1258_;
v___y_1235_ = v___y_1264_;
v___y_1236_ = v___y_1263_;
v___y_1237_ = v___y_1262_;
v___y_1238_ = v___y_1260_;
v___y_1239_ = v___y_1264_;
goto v___jp_1231_;
}
else
{
lean_object* v_val_1266_; 
v_val_1266_ = lean_ctor_get(v___x_1265_, 0);
lean_inc(v_val_1266_);
lean_dec_ref_known(v___x_1265_, 1);
v___y_1232_ = v___y_1259_;
v___y_1233_ = v___y_1260_;
v___y_1234_ = v___y_1258_;
v___y_1235_ = v___y_1264_;
v___y_1236_ = v___y_1263_;
v___y_1237_ = v___y_1262_;
v___y_1238_ = v___y_1260_;
v___y_1239_ = v_val_1266_;
goto v___jp_1231_;
}
}
v___jp_1267_:
{
lean_object* v_toCold_1270_; lean_object* v_ref_1271_; uint8_t v_suppressElabErrors_1272_; lean_object* v___x_1273_; lean_object* v___f_1274_; lean_object* v_ref_1275_; lean_object* v___x_1276_; 
v_toCold_1270_ = lean_ctor_get(v___y_1188_, 0);
v_ref_1271_ = lean_ctor_get(v___y_1188_, 2);
v_suppressElabErrors_1272_ = lean_ctor_get_uint8(v___y_1188_, sizeof(void*)*3 + 2);
v___x_1273_ = lean_box(v_suppressElabErrors_1272_);
v___f_1274_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1274_, 0, v___x_1273_);
v_ref_1275_ = l_Lean_replaceRef(v_ref_1182_, v_ref_1271_);
v___x_1276_ = l_Lean_Syntax_getPos_x3f(v_ref_1275_, v___y_1268_);
if (lean_obj_tag(v___x_1276_) == 0)
{
lean_object* v___x_1277_; 
v___x_1277_ = lean_unsigned_to_nat(0u);
v___y_1258_ = v_suppressElabErrors_1272_;
v___y_1259_ = v___f_1274_;
v___y_1260_ = v_toCold_1270_;
v___y_1261_ = v_ref_1275_;
v___y_1262_ = v___y_1269_;
v___y_1263_ = v___y_1268_;
v___y_1264_ = v___x_1277_;
goto v___jp_1257_;
}
else
{
lean_object* v_val_1278_; 
v_val_1278_ = lean_ctor_get(v___x_1276_, 0);
lean_inc(v_val_1278_);
lean_dec_ref_known(v___x_1276_, 1);
v___y_1258_ = v_suppressElabErrors_1272_;
v___y_1259_ = v___f_1274_;
v___y_1260_ = v_toCold_1270_;
v___y_1261_ = v_ref_1275_;
v___y_1262_ = v___y_1269_;
v___y_1263_ = v___y_1268_;
v___y_1264_ = v_val_1278_;
goto v___jp_1257_;
}
}
v___jp_1280_:
{
uint8_t v___x_1282_; uint8_t v___x_1283_; 
v___x_1282_ = 1;
v___x_1283_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1184_, v___x_1282_);
if (v___x_1283_ == 0)
{
v___y_1268_ = v___y_1281_;
v___y_1269_ = v_severity_1184_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1284_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1188_);
v___x_1285_ = l_Lean_warningAsError;
v___x_1286_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1284_, v___x_1285_);
lean_dec_ref(v___x_1284_);
if (v___x_1286_ == 0)
{
v___y_1268_ = v___y_1281_;
v___y_1269_ = v_severity_1184_;
goto v___jp_1267_;
}
else
{
v___y_1268_ = v___y_1281_;
v___y_1269_ = v___x_1279_;
goto v___jp_1267_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___boxed(lean_object* v_ref_1291_, lean_object* v_msgData_1292_, lean_object* v_severity_1293_, lean_object* v_isSilent_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
uint8_t v_severity_boxed_1300_; uint8_t v_isSilent_boxed_1301_; lean_object* v_res_1302_; 
v_severity_boxed_1300_ = lean_unbox(v_severity_1293_);
v_isSilent_boxed_1301_ = lean_unbox(v_isSilent_1294_);
v_res_1302_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(v_ref_1291_, v_msgData_1292_, v_severity_boxed_1300_, v_isSilent_boxed_1301_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v_ref_1291_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(lean_object* v_msgData_1303_, uint8_t v_severity_1304_, uint8_t v_isSilent_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_){
_start:
{
lean_object* v_ref_1311_; lean_object* v___x_1312_; 
v_ref_1311_ = lean_ctor_get(v___y_1308_, 2);
v___x_1312_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(v_ref_1311_, v_msgData_1303_, v_severity_1304_, v_isSilent_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49___boxed(lean_object* v_msgData_1313_, lean_object* v_severity_1314_, lean_object* v_isSilent_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
uint8_t v_severity_boxed_1321_; uint8_t v_isSilent_boxed_1322_; lean_object* v_res_1323_; 
v_severity_boxed_1321_ = lean_unbox(v_severity_1314_);
v_isSilent_boxed_1322_ = lean_unbox(v_isSilent_1315_);
v_res_1323_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(v_msgData_1313_, v_severity_boxed_1321_, v_isSilent_boxed_1322_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(lean_object* v_msgData_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
uint8_t v___x_1330_; uint8_t v___x_1331_; lean_object* v___x_1332_; 
v___x_1330_ = 1;
v___x_1331_ = 0;
v___x_1332_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(v_msgData_1324_, v___x_1330_, v___x_1331_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46___boxed(lean_object* v_msgData_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(v_msgData_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
lean_dec(v___y_1337_);
lean_dec_ref(v___y_1336_);
lean_dec(v___y_1335_);
lean_dec_ref(v___y_1334_);
return v_res_1339_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1341_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0));
v___x_1342_ = l_Lean_stringToMessageData(v___x_1341_);
return v___x_1342_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3(void){
_start:
{
lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1344_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2));
v___x_1345_ = l_Lean_stringToMessageData(v___x_1344_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(lean_object* v_id_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v___x_1352_; lean_object* v_env_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v_a_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1376_; 
v___x_1352_ = lean_st_ref_get(v___y_1350_);
v_env_1353_ = lean_ctor_get(v___x_1352_, 0);
lean_inc_ref(v_env_1353_);
lean_dec(v___x_1352_);
v___x_1354_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1355_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v___x_1354_, v___y_1349_);
v_a_1356_ = lean_ctor_get(v___x_1355_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1355_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1358_ = v___x_1355_;
v_isShared_1359_ = v_isSharedCheck_1376_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_a_1356_);
lean_dec(v___x_1355_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1376_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
uint8_t v_isExporting_1365_; 
v_isExporting_1365_ = lean_ctor_get_uint8(v_env_1353_, sizeof(void*)*13);
lean_dec_ref(v_env_1353_);
if (v_isExporting_1365_ == 0)
{
lean_dec(v_a_1356_);
lean_dec(v_id_1346_);
goto v___jp_1360_;
}
else
{
lean_object* v_val_1366_; uint8_t v___x_1367_; 
v_val_1366_ = lean_ctor_get(v_a_1356_, 0);
lean_inc(v_val_1366_);
lean_dec(v_a_1356_);
v___x_1367_ = l_Lean_isPrivateName(v_id_1346_);
if (v___x_1367_ == 0)
{
lean_dec(v_val_1366_);
lean_dec(v_id_1346_);
goto v___jp_1360_;
}
else
{
uint8_t v___x_1368_; 
v___x_1368_ = lean_unbox(v_val_1366_);
lean_dec(v_val_1366_);
if (v___x_1368_ == 0)
{
lean_dec(v_id_1346_);
goto v___jp_1360_;
}
else
{
lean_object* v___x_1369_; uint8_t v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
lean_del_object(v___x_1358_);
v___x_1369_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1);
v___x_1370_ = 0;
v___x_1371_ = l_Lean_MessageData_ofConstName(v_id_1346_, v___x_1370_);
v___x_1372_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1369_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
v___x_1373_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3);
v___x_1374_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1374_, 0, v___x_1372_);
lean_ctor_set(v___x_1374_, 1, v___x_1373_);
v___x_1375_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(v___x_1374_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
return v___x_1375_;
}
}
}
v___jp_1360_:
{
lean_object* v___x_1361_; lean_object* v___x_1363_; 
v___x_1361_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0));
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 0, v___x_1361_);
v___x_1363_ = v___x_1358_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___boxed(lean_object* v_id_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(v_id_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(lean_object* v_x_1384_){
_start:
{
if (lean_obj_tag(v_x_1384_) == 0)
{
lean_object* v___x_1385_; 
v___x_1385_ = lean_box(0);
return v___x_1385_;
}
else
{
lean_object* v_head_1386_; lean_object* v_tail_1387_; lean_object* v_fst_1388_; uint8_t v___x_1389_; 
v_head_1386_ = lean_ctor_get(v_x_1384_, 0);
v_tail_1387_ = lean_ctor_get(v_x_1384_, 1);
v_fst_1388_ = lean_ctor_get(v_head_1386_, 0);
v___x_1389_ = l_Lean_isPrivateName(v_fst_1388_);
if (v___x_1389_ == 0)
{
v_x_1384_ = v_tail_1387_;
goto _start;
}
else
{
lean_object* v___x_1391_; 
lean_inc(v_head_1386_);
v___x_1391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1391_, 0, v_head_1386_);
return v___x_1391_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40___boxed(lean_object* v_x_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_x_1392_);
lean_dec(v_x_1392_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(lean_object* v_id_1394_, uint8_t v_enableLog_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v___x_1401_; lean_object* v_toCold_1402_; lean_object* v_env_1403_; lean_object* v_currNamespace_1404_; lean_object* v_openDecls_1405_; lean_object* v___x_1406_; lean_object* v_res_1407_; lean_object* v___x_1411_; 
v___x_1401_ = lean_st_ref_get(v___y_1399_);
v_toCold_1402_ = lean_ctor_get(v___y_1398_, 0);
v_env_1403_ = lean_ctor_get(v___x_1401_, 0);
lean_inc_ref(v_env_1403_);
lean_dec(v___x_1401_);
v_currNamespace_1404_ = lean_ctor_get(v_toCold_1402_, 4);
v_openDecls_1405_ = lean_ctor_get(v_toCold_1402_, 5);
v___x_1406_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1398_);
lean_inc(v_openDecls_1405_);
lean_inc(v_currNamespace_1404_);
v_res_1407_ = l_Lean_ResolveName_resolveGlobalName(v_env_1403_, v___x_1406_, v_currNamespace_1404_, v_openDecls_1405_, v_id_1394_);
lean_dec_ref(v___x_1406_);
lean_dec_ref(v_env_1403_);
v___x_1411_ = lean_st_ref_get(v___y_1399_);
if (v_enableLog_1395_ == 0)
{
lean_dec(v___x_1411_);
goto v___jp_1408_;
}
else
{
lean_object* v_env_1412_; uint8_t v_isExporting_1413_; 
v_env_1412_ = lean_ctor_get(v___x_1411_, 0);
lean_inc_ref(v_env_1412_);
lean_dec(v___x_1411_);
v_isExporting_1413_ = lean_ctor_get_uint8(v_env_1412_, sizeof(void*)*13);
lean_dec_ref(v_env_1412_);
if (v_isExporting_1413_ == 0)
{
goto v___jp_1408_;
}
else
{
lean_object* v___x_1414_; 
v___x_1414_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_res_1407_);
if (lean_obj_tag(v___x_1414_) == 1)
{
lean_object* v_val_1415_; lean_object* v_fst_1416_; lean_object* v___x_1417_; 
v_val_1415_ = lean_ctor_get(v___x_1414_, 0);
lean_inc(v_val_1415_);
lean_dec_ref_known(v___x_1414_, 1);
v_fst_1416_ = lean_ctor_get(v_val_1415_, 0);
lean_inc(v_fst_1416_);
lean_dec(v_val_1415_);
v___x_1417_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(v_fst_1416_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
if (lean_obj_tag(v___x_1417_) == 0)
{
lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1426_; 
v_a_1418_ = lean_ctor_get(v___x_1417_, 0);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1420_ = v___x_1417_;
v_isShared_1421_ = v_isSharedCheck_1426_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_dec(v___x_1417_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1426_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
if (lean_obj_tag(v_a_1418_) == 0)
{
lean_object* v___x_1422_; lean_object* v___x_1424_; 
lean_dec(v_res_1407_);
v___x_1422_ = lean_box(0);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v___x_1422_);
v___x_1424_ = v___x_1420_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1422_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
else
{
lean_dec_ref_known(v_a_1418_, 1);
lean_del_object(v___x_1420_);
goto v___jp_1408_;
}
}
}
else
{
lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1434_; 
lean_dec(v_res_1407_);
v_a_1427_ = lean_ctor_get(v___x_1417_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1429_ = v___x_1417_;
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_dec(v___x_1417_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1432_; 
if (v_isShared_1430_ == 0)
{
v___x_1432_ = v___x_1429_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_a_1427_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
}
else
{
lean_dec(v___x_1414_);
goto v___jp_1408_;
}
}
}
v___jp_1408_:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1409_, 0, v_res_1407_);
v___x_1410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1409_);
return v___x_1410_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32___boxed(lean_object* v_id_1435_, lean_object* v_enableLog_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
uint8_t v_enableLog_boxed_1442_; lean_object* v_res_1443_; 
v_enableLog_boxed_1442_ = lean_unbox(v_enableLog_1436_);
v_res_1443_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(v_id_1435_, v_enableLog_boxed_1442_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(lean_object* v___x_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1444_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed(lean_object* v___x_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
v_res_1457_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(v___x_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object* v_n_u2080_1462_, lean_object* v_filter_1463_, lean_object* v_view_x3f_1464_, lean_object* v_n_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_){
_start:
{
lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1541_; 
if (lean_obj_tag(v_view_x3f_1464_) == 1)
{
lean_object* v_val_1568_; lean_object* v_imported_1569_; lean_object* v_ctx_1570_; lean_object* v_scopes_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1579_; 
v_val_1568_ = lean_ctor_get(v_view_x3f_1464_, 0);
lean_inc(v_val_1568_);
lean_dec_ref_known(v_view_x3f_1464_, 1);
v_imported_1569_ = lean_ctor_get(v_val_1568_, 1);
v_ctx_1570_ = lean_ctor_get(v_val_1568_, 2);
v_scopes_1571_ = lean_ctor_get(v_val_1568_, 3);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_val_1568_);
if (v_isSharedCheck_1579_ == 0)
{
lean_object* v_unused_1580_; 
v_unused_1580_ = lean_ctor_get(v_val_1568_, 0);
lean_dec(v_unused_1580_);
v___x_1573_ = v_val_1568_;
v_isShared_1574_ = v_isSharedCheck_1579_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_scopes_1571_);
lean_inc(v_ctx_1570_);
lean_inc(v_imported_1569_);
lean_dec(v_val_1568_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1579_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v___x_1576_; 
if (v_isShared_1574_ == 0)
{
lean_ctor_set(v___x_1573_, 0, v_n_1465_);
v___x_1576_ = v___x_1573_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_n_1465_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_imported_1569_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_ctx_1570_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_scopes_1571_);
v___x_1576_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
lean_object* v___x_1577_; 
v___x_1577_ = l_Lean_MacroScopesView_review(v___x_1576_);
v___y_1541_ = v___x_1577_;
goto v___jp_1540_;
}
}
}
else
{
lean_dec(v_view_x3f_1464_);
v___y_1541_ = v_n_1465_;
goto v___jp_1540_;
}
v___jp_1471_:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
return v___x_1473_;
}
v___jp_1474_:
{
lean_object* v___x_1477_; 
lean_inc_ref(v___y_1476_);
lean_inc(v___y_1469_);
lean_inc_ref(v___y_1468_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
v___x_1477_ = lean_apply_5(v___y_1476_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, lean_box(0));
if (lean_obj_tag(v___x_1477_) == 0)
{
lean_object* v_a_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1497_; 
v_a_1478_ = lean_ctor_get(v___x_1477_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1477_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1480_ = v___x_1477_;
v_isShared_1481_ = v_isSharedCheck_1497_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_a_1478_);
lean_dec(v___x_1477_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1497_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
if (lean_obj_tag(v_a_1478_) == 0)
{
lean_object* v___x_1482_; lean_object* v___x_1484_; 
lean_dec(v___y_1475_);
v___x_1482_ = lean_box(0);
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 0, v___x_1482_);
v___x_1484_ = v___x_1480_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v___x_1482_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
else
{
lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1495_; 
v_isSharedCheck_1495_ = !lean_is_exclusive(v_a_1478_);
if (v_isSharedCheck_1495_ == 0)
{
lean_object* v_unused_1496_; 
v_unused_1496_ = lean_ctor_get(v_a_1478_, 0);
lean_dec(v_unused_1496_);
v___x_1487_ = v_a_1478_;
v_isShared_1488_ = v_isSharedCheck_1495_;
goto v_resetjp_1486_;
}
else
{
lean_dec(v_a_1478_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1495_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1490_; 
if (v_isShared_1488_ == 0)
{
lean_ctor_set(v___x_1487_, 0, v___y_1475_);
v___x_1490_ = v___x_1487_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v___y_1475_);
v___x_1490_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
lean_object* v___x_1492_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 0, v___x_1490_);
v___x_1492_ = v___x_1480_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v___x_1490_);
v___x_1492_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
return v___x_1492_;
}
}
}
}
}
}
else
{
lean_object* v_a_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1505_; 
lean_dec(v___y_1475_);
v_a_1498_ = lean_ctor_get(v___x_1477_, 0);
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1477_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1500_ = v___x_1477_;
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_a_1498_);
lean_dec(v___x_1477_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1503_; 
if (v_isShared_1501_ == 0)
{
v___x_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_a_1498_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
}
v___jp_1506_:
{
lean_object* v___x_1509_; 
lean_inc_ref(v___y_1508_);
lean_inc(v___y_1469_);
lean_inc_ref(v___y_1468_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
v___x_1509_ = lean_apply_5(v___y_1508_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, lean_box(0));
if (lean_obj_tag(v___x_1509_) == 0)
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1531_; 
v_a_1510_ = lean_ctor_get(v___x_1509_, 0);
v_isSharedCheck_1531_ = !lean_is_exclusive(v___x_1509_);
if (v_isSharedCheck_1531_ == 0)
{
v___x_1512_ = v___x_1509_;
v_isShared_1513_ = v_isSharedCheck_1531_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v___x_1509_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1531_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
if (lean_obj_tag(v_a_1510_) == 0)
{
lean_object* v___x_1514_; lean_object* v___x_1516_; 
lean_dec(v___y_1507_);
lean_dec_ref(v_filter_1463_);
v___x_1514_ = lean_box(0);
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 0, v___x_1514_);
v___x_1516_ = v___x_1512_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1514_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
return v___x_1516_;
}
}
else
{
lean_object* v___x_1518_; 
lean_dec_ref_known(v_a_1510_, 1);
lean_del_object(v___x_1512_);
lean_inc(v___y_1469_);
lean_inc_ref(v___y_1468_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
lean_inc(v___y_1507_);
v___x_1518_ = lean_apply_6(v_filter_1463_, v___y_1507_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, lean_box(0));
if (lean_obj_tag(v___x_1518_) == 0)
{
lean_object* v_a_1519_; uint8_t v___x_1520_; 
v_a_1519_ = lean_ctor_get(v___x_1518_, 0);
lean_inc(v_a_1519_);
lean_dec_ref_known(v___x_1518_, 1);
v___x_1520_ = lean_unbox(v_a_1519_);
lean_dec(v_a_1519_);
if (v___x_1520_ == 0)
{
lean_object* v___f_1521_; 
v___f_1521_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1475_ = v___y_1507_;
v___y_1476_ = v___f_1521_;
goto v___jp_1474_;
}
else
{
lean_object* v___f_1522_; 
v___f_1522_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1475_ = v___y_1507_;
v___y_1476_ = v___f_1522_;
goto v___jp_1474_;
}
}
else
{
lean_object* v_a_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1530_; 
lean_dec(v___y_1507_);
v_a_1523_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1530_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1525_ = v___x_1518_;
v_isShared_1526_ = v_isSharedCheck_1530_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_a_1523_);
lean_dec(v___x_1518_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1530_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1528_; 
if (v_isShared_1526_ == 0)
{
v___x_1528_ = v___x_1525_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_a_1523_);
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
}
else
{
lean_object* v_a_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1539_; 
lean_dec(v___y_1507_);
lean_dec_ref(v_filter_1463_);
v_a_1532_ = lean_ctor_get(v___x_1509_, 0);
v_isSharedCheck_1539_ = !lean_is_exclusive(v___x_1509_);
if (v_isSharedCheck_1539_ == 0)
{
v___x_1534_ = v___x_1509_;
v_isShared_1535_ = v_isSharedCheck_1539_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_a_1532_);
lean_dec(v___x_1509_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1539_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1537_; 
if (v_isShared_1535_ == 0)
{
v___x_1537_ = v___x_1534_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_a_1532_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
return v___x_1537_;
}
}
}
}
v___jp_1540_:
{
uint8_t v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = 0;
lean_inc(v___y_1541_);
v___x_1543_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(v___y_1541_, v___x_1542_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
if (lean_obj_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1559_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1546_ = v___x_1543_;
v_isShared_1547_ = v_isSharedCheck_1559_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1559_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
if (lean_obj_tag(v_a_1544_) == 0)
{
lean_object* v___x_1548_; lean_object* v___x_1550_; 
lean_dec(v___y_1541_);
lean_dec_ref(v_filter_1463_);
v___x_1548_ = lean_box(0);
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 0, v___x_1548_);
v___x_1550_ = v___x_1546_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v___x_1548_);
v___x_1550_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
return v___x_1550_;
}
}
else
{
lean_object* v_val_1552_; 
lean_del_object(v___x_1546_);
v_val_1552_ = lean_ctor_get(v_a_1544_, 0);
lean_inc(v_val_1552_);
lean_dec_ref_known(v_a_1544_, 1);
if (lean_obj_tag(v_val_1552_) == 1)
{
lean_object* v_head_1553_; lean_object* v_tail_1554_; 
v_head_1553_ = lean_ctor_get(v_val_1552_, 0);
lean_inc(v_head_1553_);
v_tail_1554_ = lean_ctor_get(v_val_1552_, 1);
lean_inc(v_tail_1554_);
lean_dec_ref_known(v_val_1552_, 2);
if (lean_obj_tag(v_tail_1554_) == 0)
{
lean_object* v_fst_1555_; uint8_t v___x_1556_; 
v_fst_1555_ = lean_ctor_get(v_head_1553_, 0);
lean_inc(v_fst_1555_);
lean_dec(v_head_1553_);
v___x_1556_ = lean_name_eq(v_fst_1555_, v_n_u2080_1462_);
lean_dec(v_fst_1555_);
if (v___x_1556_ == 0)
{
lean_object* v___f_1557_; 
v___f_1557_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1507_ = v___y_1541_;
v___y_1508_ = v___f_1557_;
goto v___jp_1506_;
}
else
{
lean_object* v___f_1558_; 
v___f_1558_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1507_ = v___y_1541_;
v___y_1508_ = v___f_1558_;
goto v___jp_1506_;
}
}
else
{
lean_dec(v_tail_1554_);
lean_dec(v_head_1553_);
lean_dec(v___y_1541_);
lean_dec_ref(v_filter_1463_);
goto v___jp_1471_;
}
}
else
{
lean_dec(v_val_1552_);
lean_dec(v___y_1541_);
lean_dec_ref(v_filter_1463_);
goto v___jp_1471_;
}
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1567_; 
lean_dec(v___y_1541_);
lean_dec_ref(v_filter_1463_);
v_a_1560_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1562_ = v___x_1543_;
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_a_1560_);
lean_dec(v___x_1543_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1565_; 
if (v_isShared_1563_ == 0)
{
v___x_1565_ = v___x_1562_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_a_1560_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object* v_n_u2080_1581_, lean_object* v_filter_1582_, lean_object* v_view_x3f_1583_, lean_object* v_n_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
v_res_1590_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1581_, v_filter_1582_, v_view_x3f_1583_, v_n_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v_n_u2080_1581_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(lean_object* v_n_u2080_1591_, lean_object* v_filter_1592_, lean_object* v_view_x3f_1593_, lean_object* v_a_1594_, lean_object* v_b_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_){
_start:
{
lean_object* v___x_1601_; lean_object* v_it_1603_; lean_object* v_out_1604_; lean_object* v___x_1644_; 
v___x_1601_ = lean_box(0);
v___x_1644_ = lean_box(0);
switch(lean_obj_tag(v_a_1594_))
{
case 0:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; 
lean_dec(v_view_x3f_1593_);
lean_dec_ref(v_filter_1592_);
v___x_1645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1645_, 0, v_b_1595_);
v___x_1646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1645_);
return v___x_1646_;
}
case 1:
{
lean_object* v_pre_1647_; lean_object* v_str_1648_; lean_object* v___x_1649_; 
v_pre_1647_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_pre_1647_);
v_str_1648_ = lean_ctor_get(v_a_1594_, 1);
lean_inc_ref(v_str_1648_);
lean_dec_ref_known(v_a_1594_, 2);
v___x_1649_ = l_Lean_Name_str___override(v___x_1644_, v_str_1648_);
v_it_1603_ = v_pre_1647_;
v_out_1604_ = v___x_1649_;
goto v___jp_1602_;
}
default: 
{
lean_object* v_pre_1650_; lean_object* v_i_1651_; lean_object* v___x_1652_; 
v_pre_1650_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_pre_1650_);
v_i_1651_ = lean_ctor_get(v_a_1594_, 1);
lean_inc(v_i_1651_);
lean_dec_ref_known(v_a_1594_, 2);
v___x_1652_ = l_Lean_Name_num___override(v___x_1644_, v_i_1651_);
v_it_1603_ = v_pre_1650_;
v_out_1604_ = v___x_1652_;
goto v___jp_1602_;
}
}
v___jp_1602_:
{
lean_object* v_snd_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1642_; 
v_snd_1605_ = lean_ctor_get(v_b_1595_, 1);
v_isSharedCheck_1642_ = !lean_is_exclusive(v_b_1595_);
if (v_isSharedCheck_1642_ == 0)
{
lean_object* v_unused_1643_; 
v_unused_1643_ = lean_ctor_get(v_b_1595_, 0);
lean_dec(v_unused_1643_);
v___x_1607_ = v_b_1595_;
v_isShared_1608_ = v_isSharedCheck_1642_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_snd_1605_);
lean_dec(v_b_1595_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1642_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1609_ = l_Lean_Name_appendCore(v_out_1604_, v_snd_1605_);
lean_dec(v_out_1604_);
lean_inc(v___x_1609_);
lean_inc(v_view_x3f_1593_);
lean_inc_ref(v_filter_1592_);
v___x_1610_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1591_, v_filter_1592_, v_view_x3f_1593_, v___x_1609_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
if (lean_obj_tag(v___x_1610_) == 0)
{
lean_object* v_a_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1633_; 
v_a_1611_ = lean_ctor_get(v___x_1610_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1613_ = v___x_1610_;
v_isShared_1614_ = v_isSharedCheck_1633_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_a_1611_);
lean_dec(v___x_1610_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1633_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
if (lean_obj_tag(v_a_1611_) == 0)
{
lean_object* v___x_1616_; 
lean_del_object(v___x_1613_);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 1, v___x_1609_);
lean_ctor_set(v___x_1607_, 0, v___x_1601_);
v___x_1616_ = v___x_1607_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1601_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v___x_1609_);
v___x_1616_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
v_a_1594_ = v_it_1603_;
v_b_1595_ = v___x_1616_;
goto _start;
}
}
else
{
lean_object* v___x_1620_; 
lean_dec(v_it_1603_);
lean_dec(v_view_x3f_1593_);
lean_dec_ref(v_filter_1592_);
lean_inc_ref(v_a_1611_);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 1, v___x_1609_);
lean_ctor_set(v___x_1607_, 0, v_a_1611_);
v___x_1620_ = v___x_1607_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1611_);
lean_ctor_set(v_reuseFailAlloc_1632_, 1, v___x_1609_);
v___x_1620_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1630_; 
v_isSharedCheck_1630_ = !lean_is_exclusive(v_a_1611_);
if (v_isSharedCheck_1630_ == 0)
{
lean_object* v_unused_1631_; 
v_unused_1631_ = lean_ctor_get(v_a_1611_, 0);
lean_dec(v_unused_1631_);
v___x_1622_ = v_a_1611_;
v_isShared_1623_ = v_isSharedCheck_1630_;
goto v_resetjp_1621_;
}
else
{
lean_dec(v_a_1611_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1630_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1625_; 
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 0, v___x_1620_);
v___x_1625_ = v___x_1622_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1620_);
v___x_1625_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
lean_object* v___x_1627_; 
if (v_isShared_1614_ == 0)
{
lean_ctor_set(v___x_1613_, 0, v___x_1625_);
v___x_1627_ = v___x_1613_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1641_; 
lean_dec(v___x_1609_);
lean_del_object(v___x_1607_);
lean_dec(v_it_1603_);
lean_dec(v_view_x3f_1593_);
lean_dec_ref(v_filter_1592_);
v_a_1634_ = lean_ctor_get(v___x_1610_, 0);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1636_ = v___x_1610_;
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v___x_1610_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___x_1639_; 
if (v_isShared_1637_ == 0)
{
v___x_1639_ = v___x_1636_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_a_1634_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg___boxed(lean_object* v_n_u2080_1653_, lean_object* v_filter_1654_, lean_object* v_view_x3f_1655_, lean_object* v_a_1656_, lean_object* v_b_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_1653_, v_filter_1654_, v_view_x3f_1655_, v_a_1656_, v_b_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_);
lean_dec(v___y_1661_);
lean_dec_ref(v___y_1660_);
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v_n_u2080_1653_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(lean_object* v_n_u2080_1667_, lean_object* v_filter_1668_, lean_object* v_view_x3f_1669_, lean_object* v_n_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
lean_object* v___y_1677_; uint8_t v___x_1722_; 
v___x_1722_ = l_Lean_Name_hasMacroScopes(v_n_1670_);
if (v___x_1722_ == 0)
{
lean_object* v___f_1723_; 
v___f_1723_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1677_ = v___f_1723_;
goto v___jp_1676_;
}
else
{
lean_object* v___f_1724_; 
v___f_1724_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1677_ = v___f_1724_;
goto v___jp_1676_;
}
v___jp_1676_:
{
lean_object* v___x_1678_; 
lean_inc_ref(v___y_1677_);
lean_inc(v___y_1674_);
lean_inc_ref(v___y_1673_);
lean_inc(v___y_1672_);
lean_inc_ref(v___y_1671_);
v___x_1678_ = lean_apply_5(v___y_1677_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, lean_box(0));
if (lean_obj_tag(v___x_1678_) == 0)
{
lean_object* v_a_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1713_; 
v_a_1679_ = lean_ctor_get(v___x_1678_, 0);
v_isSharedCheck_1713_ = !lean_is_exclusive(v___x_1678_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1681_ = v___x_1678_;
v_isShared_1682_ = v_isSharedCheck_1713_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_a_1679_);
lean_dec(v___x_1678_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1713_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
if (lean_obj_tag(v_a_1679_) == 0)
{
lean_object* v___x_1683_; lean_object* v___x_1685_; 
lean_dec(v_n_1670_);
lean_dec(v_view_x3f_1669_);
lean_dec_ref(v_filter_1668_);
v___x_1683_ = lean_box(0);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v___x_1683_);
v___x_1685_ = v___x_1681_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1683_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
else
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
lean_dec_ref_known(v_a_1679_, 1);
lean_del_object(v___x_1681_);
v___x_1687_ = l_Lean_privateToUserName(v_n_1670_);
v___x_1688_ = l_Lean_Name_revIter(v___x_1687_);
lean_dec(v___x_1687_);
v___x_1689_ = lean_box(0);
v___x_1690_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0));
v___x_1691_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_1667_, v_filter_1668_, v_view_x3f_1669_, v___x_1688_, v___x_1690_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
if (lean_obj_tag(v___x_1691_) == 0)
{
lean_object* v_a_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1704_; 
v_a_1692_ = lean_ctor_get(v___x_1691_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___x_1691_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1694_ = v___x_1691_;
v_isShared_1695_ = v_isSharedCheck_1704_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_a_1692_);
lean_dec(v___x_1691_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1704_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
if (lean_obj_tag(v_a_1692_) == 0)
{
lean_object* v___x_1697_; 
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 0, v___x_1689_);
v___x_1697_ = v___x_1694_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v___x_1689_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
else
{
lean_object* v_val_1699_; lean_object* v_fst_1700_; lean_object* v___x_1702_; 
v_val_1699_ = lean_ctor_get(v_a_1692_, 0);
lean_inc(v_val_1699_);
lean_dec_ref_known(v_a_1692_, 1);
v_fst_1700_ = lean_ctor_get(v_val_1699_, 0);
lean_inc(v_fst_1700_);
lean_dec(v_val_1699_);
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 0, v_fst_1700_);
v___x_1702_ = v___x_1694_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_fst_1700_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
else
{
lean_object* v_a_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1712_; 
v_a_1705_ = lean_ctor_get(v___x_1691_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1691_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1707_ = v___x_1691_;
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_a_1705_);
lean_dec(v___x_1691_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_a_1705_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
}
}
}
else
{
lean_object* v_a_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1721_; 
lean_dec(v_n_1670_);
lean_dec(v_view_x3f_1669_);
lean_dec_ref(v_filter_1668_);
v_a_1714_ = lean_ctor_get(v___x_1678_, 0);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1678_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1716_ = v___x_1678_;
v_isShared_1717_ = v_isSharedCheck_1721_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_a_1714_);
lean_dec(v___x_1678_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1721_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1719_; 
if (v_isShared_1717_ == 0)
{
v___x_1719_ = v___x_1716_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_a_1714_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___boxed(lean_object* v_n_u2080_1725_, lean_object* v_filter_1726_, lean_object* v_view_x3f_1727_, lean_object* v_n_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1725_, v_filter_1726_, v_view_x3f_1727_, v_n_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v_n_u2080_1725_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(lean_object* v_n_u2080_1735_, lean_object* v_filter_1736_, lean_object* v_as_1737_, lean_object* v_i_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
lean_object* v___x_1744_; uint8_t v___x_1745_; 
v___x_1744_ = lean_array_get_size(v_as_1737_);
v___x_1745_ = lean_nat_dec_lt(v_i_1738_, v___x_1744_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1746_; lean_object* v___x_1747_; 
lean_dec(v_i_1738_);
lean_dec_ref(v_filter_1736_);
v___x_1746_ = lean_box(0);
v___x_1747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1746_);
return v___x_1747_;
}
else
{
lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1748_ = lean_box(0);
v___x_1749_ = lean_array_fget_borrowed(v_as_1737_, v_i_1738_);
lean_inc(v___x_1749_);
lean_inc_ref(v_filter_1736_);
v___x_1750_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1735_, v_filter_1736_, v___x_1748_, v___x_1749_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
if (lean_obj_tag(v___x_1750_) == 0)
{
lean_object* v_a_1751_; 
v_a_1751_ = lean_ctor_get(v___x_1750_, 0);
if (lean_obj_tag(v_a_1751_) == 0)
{
lean_object* v___x_1752_; lean_object* v___x_1753_; 
lean_dec_ref_known(v___x_1750_, 1);
v___x_1752_ = lean_unsigned_to_nat(1u);
v___x_1753_ = lean_nat_add(v_i_1738_, v___x_1752_);
lean_dec(v_i_1738_);
v_i_1738_ = v___x_1753_;
goto _start;
}
else
{
lean_dec(v_i_1738_);
lean_dec_ref(v_filter_1736_);
return v___x_1750_;
}
}
else
{
lean_dec(v_i_1738_);
lean_dec_ref(v_filter_1736_);
return v___x_1750_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23___boxed(lean_object* v_n_u2080_1755_, lean_object* v_filter_1756_, lean_object* v_as_1757_, lean_object* v_i_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_res_1764_; 
v_res_1764_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(v_n_u2080_1755_, v_filter_1756_, v_as_1757_, v_i_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec_ref(v_as_1757_);
lean_dec(v_n_u2080_1755_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(lean_object* v_n_u2081_1765_, lean_object* v_as_1766_, size_t v_i_1767_, size_t v_stop_1768_, lean_object* v_b_1769_){
_start:
{
lean_object* v___y_1771_; uint8_t v___x_1775_; 
v___x_1775_ = lean_usize_dec_eq(v_i_1767_, v_stop_1768_);
if (v___x_1775_ == 0)
{
lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1776_ = lean_array_uget_borrowed(v_as_1766_, v_i_1767_);
v___x_1777_ = l_Lean_Name_getPrefix(v___x_1776_);
v___x_1778_ = l_Lean_Name_getPrefix(v_n_u2081_1765_);
v___x_1779_ = l_Lean_Name_isPrefixOf(v___x_1777_, v___x_1778_);
lean_dec(v___x_1778_);
lean_dec(v___x_1777_);
if (v___x_1779_ == 0)
{
v___y_1771_ = v_b_1769_;
goto v___jp_1770_;
}
else
{
lean_object* v___x_1780_; 
lean_inc(v___x_1776_);
v___x_1780_ = lean_array_push(v_b_1769_, v___x_1776_);
v___y_1771_ = v___x_1780_;
goto v___jp_1770_;
}
}
else
{
return v_b_1769_;
}
v___jp_1770_:
{
size_t v___x_1772_; size_t v___x_1773_; 
v___x_1772_ = ((size_t)1ULL);
v___x_1773_ = lean_usize_add(v_i_1767_, v___x_1772_);
v_i_1767_ = v___x_1773_;
v_b_1769_ = v___y_1771_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24___boxed(lean_object* v_n_u2081_1781_, lean_object* v_as_1782_, lean_object* v_i_1783_, lean_object* v_stop_1784_, lean_object* v_b_1785_){
_start:
{
size_t v_i_boxed_1786_; size_t v_stop_boxed_1787_; lean_object* v_res_1788_; 
v_i_boxed_1786_ = lean_unbox_usize(v_i_1783_);
lean_dec(v_i_1783_);
v_stop_boxed_1787_ = lean_unbox_usize(v_stop_1784_);
lean_dec(v_stop_1784_);
v_res_1788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(v_n_u2081_1781_, v_as_1782_, v_i_boxed_1786_, v_stop_boxed_1787_, v_b_1785_);
lean_dec_ref(v_as_1782_);
lean_dec(v_n_u2081_1781_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object* v_n_u2080_1791_, uint8_t v_fullNames_1792_, uint8_t v_allowHorizAliases_1793_, lean_object* v_filter_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v_view_1800_; lean_object* v_name_1801_; lean_object* v_n_u2081_1802_; 
lean_inc(v_n_u2080_1791_);
v_view_1800_ = l_Lean_extractMacroScopes(v_n_u2080_1791_);
v_name_1801_ = lean_ctor_get(v_view_1800_, 0);
lean_inc(v_name_1801_);
v_n_u2081_1802_ = l_Lean_privateToUserName(v_name_1801_);
if (v_fullNames_1792_ == 0)
{
lean_object* v___x_1803_; lean_object* v_aliases_1805_; lean_object* v_env_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1803_ = lean_st_ref_get(v___y_1798_);
v_env_1820_ = lean_ctor_get(v___x_1803_, 0);
lean_inc_ref(v_env_1820_);
lean_dec(v___x_1803_);
lean_inc(v_n_u2080_1791_);
v___x_1821_ = l_Lean_getRevAliases(v_env_1820_, v_n_u2080_1791_);
lean_dec_ref(v_env_1820_);
v___x_1822_ = lean_array_mk(v___x_1821_);
if (v_allowHorizAliases_1793_ == 0)
{
lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; uint8_t v___x_1826_; 
v___x_1823_ = lean_unsigned_to_nat(0u);
v___x_1824_ = lean_array_get_size(v___x_1822_);
v___x_1825_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_1826_ = lean_nat_dec_lt(v___x_1823_, v___x_1824_);
if (v___x_1826_ == 0)
{
lean_dec_ref(v___x_1822_);
v_aliases_1805_ = v___x_1825_;
goto v___jp_1804_;
}
else
{
size_t v___x_1827_; size_t v___x_1828_; lean_object* v___x_1829_; 
v___x_1827_ = ((size_t)0ULL);
v___x_1828_ = lean_usize_of_nat(v___x_1824_);
v___x_1829_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(v_n_u2081_1802_, v___x_1822_, v___x_1827_, v___x_1828_, v___x_1825_);
lean_dec_ref(v___x_1822_);
v_aliases_1805_ = v___x_1829_;
goto v___jp_1804_;
}
}
else
{
v_aliases_1805_ = v___x_1822_;
goto v___jp_1804_;
}
v___jp_1804_:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_filter_1794_);
v___x_1807_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(v_n_u2080_1791_, v_filter_1794_, v_aliases_1805_, v___x_1806_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
lean_dec_ref(v_aliases_1805_);
if (lean_obj_tag(v___x_1807_) == 0)
{
lean_object* v_a_1808_; 
v_a_1808_ = lean_ctor_get(v___x_1807_, 0);
if (lean_obj_tag(v_a_1808_) == 0)
{
lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1818_; 
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1807_);
if (v_isSharedCheck_1818_ == 0)
{
lean_object* v_unused_1819_; 
v_unused_1819_ = lean_ctor_get(v___x_1807_, 0);
lean_dec(v_unused_1819_);
v___x_1810_ = v___x_1807_;
v_isShared_1811_ = v_isSharedCheck_1818_;
goto v_resetjp_1809_;
}
else
{
lean_dec(v___x_1807_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1818_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v___x_1813_; 
if (v_isShared_1811_ == 0)
{
lean_ctor_set_tag(v___x_1810_, 1);
lean_ctor_set(v___x_1810_, 0, v_view_1800_);
v___x_1813_ = v___x_1810_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_view_1800_);
v___x_1813_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1814_ = l_Lean_rootNamespace;
v___x_1815_ = l_Lean_Name_append(v___x_1814_, v_n_u2081_1802_);
v___x_1816_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1791_, v_filter_1794_, v___x_1813_, v___x_1815_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
lean_dec(v_n_u2080_1791_);
return v___x_1816_;
}
}
}
else
{
lean_dec(v_n_u2081_1802_);
lean_dec_ref(v_view_1800_);
lean_dec_ref(v_filter_1794_);
lean_dec(v_n_u2080_1791_);
return v___x_1807_;
}
}
else
{
lean_dec(v_n_u2081_1802_);
lean_dec_ref(v_view_1800_);
lean_dec_ref(v_filter_1794_);
lean_dec(v_n_u2080_1791_);
return v___x_1807_;
}
}
}
else
{
lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1830_, 0, v_view_1800_);
lean_inc(v_n_u2081_1802_);
lean_inc_ref(v___x_1830_);
lean_inc_ref(v_filter_1794_);
v___x_1831_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1791_, v_filter_1794_, v___x_1830_, v_n_u2081_1802_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
if (lean_obj_tag(v___x_1831_) == 0)
{
lean_object* v_a_1832_; 
v_a_1832_ = lean_ctor_get(v___x_1831_, 0);
if (lean_obj_tag(v_a_1832_) == 0)
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
lean_dec_ref_known(v___x_1831_, 1);
v___x_1833_ = l_Lean_rootNamespace;
v___x_1834_ = l_Lean_Name_append(v___x_1833_, v_n_u2081_1802_);
v___x_1835_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1791_, v_filter_1794_, v___x_1830_, v___x_1834_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
lean_dec(v_n_u2080_1791_);
return v___x_1835_;
}
else
{
lean_dec_ref_known(v___x_1830_, 1);
lean_dec(v_n_u2081_1802_);
lean_dec_ref(v_filter_1794_);
lean_dec(v_n_u2080_1791_);
return v___x_1831_;
}
}
else
{
lean_dec_ref_known(v___x_1830_, 1);
lean_dec(v_n_u2081_1802_);
lean_dec_ref(v_filter_1794_);
lean_dec(v_n_u2080_1791_);
return v___x_1831_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___boxed(lean_object* v_n_u2080_1836_, lean_object* v_fullNames_1837_, lean_object* v_allowHorizAliases_1838_, lean_object* v_filter_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_){
_start:
{
uint8_t v_fullNames_boxed_1845_; uint8_t v_allowHorizAliases_boxed_1846_; lean_object* v_res_1847_; 
v_fullNames_boxed_1845_ = lean_unbox(v_fullNames_1837_);
v_allowHorizAliases_boxed_1846_ = lean_unbox(v_allowHorizAliases_1838_);
v_res_1847_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_1836_, v_fullNames_boxed_1845_, v_allowHorizAliases_boxed_1846_, v_filter_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(lean_object* v_localDecl_1848_, lean_object* v_givenName_1849_){
_start:
{
lean_object* v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = l_Lean_LocalDecl_userName(v_localDecl_1848_);
v___x_1851_ = lean_name_eq(v___x_1850_, v_givenName_1849_);
lean_dec(v___x_1850_);
if (v___x_1851_ == 0)
{
lean_object* v___x_1852_; 
lean_dec_ref(v_localDecl_1848_);
v___x_1852_ = lean_box(0);
return v___x_1852_;
}
else
{
lean_object* v___x_1853_; 
v___x_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1853_, 0, v_localDecl_1848_);
return v___x_1853_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0___boxed(lean_object* v_localDecl_1854_, lean_object* v_givenName_1855_){
_start:
{
lean_object* v_res_1856_; 
v_res_1856_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_localDecl_1854_, v_givenName_1855_);
lean_dec(v_givenName_1855_);
return v_res_1856_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(lean_object* v_t_1857_, lean_object* v_k_1858_){
_start:
{
if (lean_obj_tag(v_t_1857_) == 0)
{
lean_object* v_k_1859_; lean_object* v_v_1860_; lean_object* v_l_1861_; lean_object* v_r_1862_; uint8_t v___x_1863_; 
v_k_1859_ = lean_ctor_get(v_t_1857_, 1);
v_v_1860_ = lean_ctor_get(v_t_1857_, 2);
v_l_1861_ = lean_ctor_get(v_t_1857_, 3);
v_r_1862_ = lean_ctor_get(v_t_1857_, 4);
v___x_1863_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1858_, v_k_1859_);
switch(v___x_1863_)
{
case 0:
{
v_t_1857_ = v_l_1861_;
goto _start;
}
case 1:
{
lean_object* v___x_1865_; 
lean_inc(v_v_1860_);
v___x_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1865_, 0, v_v_1860_);
return v___x_1865_;
}
default: 
{
v_t_1857_ = v_r_1862_;
goto _start;
}
}
}
else
{
lean_object* v___x_1867_; 
v___x_1867_ = lean_box(0);
return v___x_1867_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg___boxed(lean_object* v_t_1868_, lean_object* v_k_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_t_1868_, v_k_1869_);
lean_dec(v_k_1869_);
lean_dec(v_t_1868_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(lean_object* v_givenName_1871_, lean_object* v_auxDeclToFullName_1872_, lean_object* v___x_1873_, lean_object* v_givenNameView_1874_, lean_object* v_as_1875_, lean_object* v_i_1876_){
_start:
{
lean_object* v_zero_1877_; uint8_t v_isZero_1878_; 
v_zero_1877_ = lean_unsigned_to_nat(0u);
v_isZero_1878_ = lean_nat_dec_eq(v_i_1876_, v_zero_1877_);
if (v_isZero_1878_ == 1)
{
lean_object* v___x_1879_; 
lean_dec(v_i_1876_);
lean_dec_ref(v_givenNameView_1874_);
lean_dec(v___x_1873_);
v___x_1879_ = lean_box(0);
return v___x_1879_;
}
else
{
lean_object* v_one_1880_; lean_object* v_n_1881_; lean_object* v___y_1883_; lean_object* v___x_1885_; 
v_one_1880_ = lean_unsigned_to_nat(1u);
v_n_1881_ = lean_nat_sub(v_i_1876_, v_one_1880_);
lean_dec(v_i_1876_);
v___x_1885_ = lean_array_fget_borrowed(v_as_1875_, v_n_1881_);
if (lean_obj_tag(v___x_1885_) == 0)
{
v_i_1876_ = v_n_1881_;
goto _start;
}
else
{
lean_object* v_val_1887_; uint8_t v___x_1888_; 
v_val_1887_ = lean_ctor_get(v___x_1885_, 0);
v___x_1888_ = l_Lean_LocalDecl_isAuxDecl(v_val_1887_);
if (v___x_1888_ == 0)
{
lean_object* v___x_1889_; 
lean_inc(v_val_1887_);
v___x_1889_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_val_1887_, v_givenName_1871_);
v___y_1883_ = v___x_1889_;
goto v___jp_1882_;
}
else
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = l_Lean_LocalDecl_fvarId(v_val_1887_);
v___x_1891_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_auxDeclToFullName_1872_, v___x_1890_);
lean_dec(v___x_1890_);
if (lean_obj_tag(v___x_1891_) == 1)
{
lean_object* v_val_1892_; lean_object* v_fullDeclView_1893_; lean_object* v_name_1894_; lean_object* v_imported_1895_; lean_object* v_ctx_1896_; lean_object* v_scopes_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1917_; 
v_val_1892_ = lean_ctor_get(v___x_1891_, 0);
lean_inc(v_val_1892_);
lean_dec_ref_known(v___x_1891_, 1);
v_fullDeclView_1893_ = l_Lean_extractMacroScopes(v_val_1892_);
v_name_1894_ = lean_ctor_get(v_fullDeclView_1893_, 0);
v_imported_1895_ = lean_ctor_get(v_fullDeclView_1893_, 1);
v_ctx_1896_ = lean_ctor_get(v_fullDeclView_1893_, 2);
v_scopes_1897_ = lean_ctor_get(v_fullDeclView_1893_, 3);
v_isSharedCheck_1917_ = !lean_is_exclusive(v_fullDeclView_1893_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1899_ = v_fullDeclView_1893_;
v_isShared_1900_ = v_isSharedCheck_1917_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_scopes_1897_);
lean_inc(v_ctx_1896_);
lean_inc(v_imported_1895_);
lean_inc(v_name_1894_);
lean_dec(v_fullDeclView_1893_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1917_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v___y_1902_; lean_object* v___x_1915_; 
lean_inc(v_name_1894_);
v___x_1915_ = l_Lean_privateToUserName_x3f(v_name_1894_);
if (lean_obj_tag(v___x_1915_) == 0)
{
v___y_1902_ = v_name_1894_;
goto v___jp_1901_;
}
else
{
lean_object* v_val_1916_; 
lean_dec(v_name_1894_);
v_val_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_val_1916_);
lean_dec_ref_known(v___x_1915_, 1);
v___y_1902_ = v_val_1916_;
goto v___jp_1901_;
}
v___jp_1901_:
{
lean_object* v_fullDeclView_1904_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 0, v___y_1902_);
v_fullDeclView_1904_ = v___x_1899_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v___y_1902_);
lean_ctor_set(v_reuseFailAlloc_1914_, 1, v_imported_1895_);
lean_ctor_set(v_reuseFailAlloc_1914_, 2, v_ctx_1896_);
lean_ctor_set(v_reuseFailAlloc_1914_, 3, v_scopes_1897_);
v_fullDeclView_1904_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
lean_object* v_fullDeclName_1905_; uint8_t v___x_1906_; 
lean_inc_ref(v_fullDeclView_1904_);
v_fullDeclName_1905_ = l_Lean_MacroScopesView_review(v_fullDeclView_1904_);
v___x_1906_ = l_Lean_Name_isPrefixOf(v___x_1873_, v_fullDeclName_1905_);
if (v___x_1906_ == 0)
{
lean_object* v___x_1907_; 
lean_dec_ref(v_fullDeclView_1904_);
lean_inc(v___x_1873_);
lean_inc_ref(v_givenNameView_1874_);
lean_inc(v_val_1887_);
v___x_1907_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_1887_, v_givenNameView_1874_, v_fullDeclName_1905_, v___x_1873_);
lean_dec(v_fullDeclName_1905_);
v___y_1883_ = v___x_1907_;
goto v___jp_1882_;
}
else
{
lean_object* v___x_1908_; lean_object* v_localDeclNameView_1909_; uint8_t v___x_1910_; 
lean_dec(v_fullDeclName_1905_);
v___x_1908_ = l_Lean_LocalDecl_userName(v_val_1887_);
v_localDeclNameView_1909_ = l_Lean_extractMacroScopes(v___x_1908_);
v___x_1910_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_1909_, v_givenNameView_1874_);
lean_dec_ref(v_localDeclNameView_1909_);
if (v___x_1910_ == 0)
{
lean_dec_ref(v_fullDeclView_1904_);
v_i_1876_ = v_n_1881_;
goto _start;
}
else
{
uint8_t v___x_1912_; 
v___x_1912_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_1874_, v_fullDeclView_1904_);
lean_dec_ref(v_fullDeclView_1904_);
if (v___x_1912_ == 0)
{
v_i_1876_ = v_n_1881_;
goto _start;
}
else
{
lean_dec(v_n_1881_);
lean_dec_ref(v_givenNameView_1874_);
lean_dec(v___x_1873_);
lean_inc_ref(v___x_1885_);
return v___x_1885_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1918_; 
lean_dec(v___x_1891_);
lean_inc(v_val_1887_);
v___x_1918_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_val_1887_, v_givenName_1871_);
v___y_1883_ = v___x_1918_;
goto v___jp_1882_;
}
}
}
v___jp_1882_:
{
if (lean_obj_tag(v___y_1883_) == 0)
{
v_i_1876_ = v_n_1881_;
goto _start;
}
else
{
lean_dec(v_n_1881_);
lean_dec_ref(v_givenNameView_1874_);
lean_dec(v___x_1873_);
return v___y_1883_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___boxed(lean_object* v_givenName_1919_, lean_object* v_auxDeclToFullName_1920_, lean_object* v___x_1921_, lean_object* v_givenNameView_1922_, lean_object* v_as_1923_, lean_object* v_i_1924_){
_start:
{
lean_object* v_res_1925_; 
v_res_1925_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1919_, v_auxDeclToFullName_1920_, v___x_1921_, v_givenNameView_1922_, v_as_1923_, v_i_1924_);
lean_dec_ref(v_as_1923_);
lean_dec(v_auxDeclToFullName_1920_);
lean_dec(v_givenName_1919_);
return v_res_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(lean_object* v_givenName_1926_, lean_object* v_auxDeclToFullName_1927_, lean_object* v___x_1928_, lean_object* v_givenNameView_1929_, lean_object* v_as_1930_, lean_object* v_i_1931_){
_start:
{
lean_object* v_zero_1932_; uint8_t v_isZero_1933_; 
v_zero_1932_ = lean_unsigned_to_nat(0u);
v_isZero_1933_ = lean_nat_dec_eq(v_i_1931_, v_zero_1932_);
if (v_isZero_1933_ == 1)
{
lean_object* v___x_1934_; 
lean_dec(v_i_1931_);
lean_dec_ref(v_givenNameView_1929_);
lean_dec(v___x_1928_);
v___x_1934_ = lean_box(0);
return v___x_1934_;
}
else
{
lean_object* v_one_1935_; lean_object* v_n_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
v_one_1935_ = lean_unsigned_to_nat(1u);
v_n_1936_ = lean_nat_sub(v_i_1931_, v_one_1935_);
lean_dec(v_i_1931_);
v___x_1937_ = lean_array_fget_borrowed(v_as_1930_, v_n_1936_);
lean_inc_ref(v_givenNameView_1929_);
lean_inc(v___x_1928_);
v___x_1938_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1926_, v_auxDeclToFullName_1927_, v___x_1928_, v_givenNameView_1929_, v___x_1937_);
if (lean_obj_tag(v___x_1938_) == 0)
{
v_i_1931_ = v_n_1936_;
goto _start;
}
else
{
lean_dec(v_n_1936_);
lean_dec_ref(v_givenNameView_1929_);
lean_dec(v___x_1928_);
return v___x_1938_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(lean_object* v_givenName_1940_, lean_object* v_auxDeclToFullName_1941_, lean_object* v___x_1942_, lean_object* v_givenNameView_1943_, lean_object* v_x_1944_){
_start:
{
if (lean_obj_tag(v_x_1944_) == 0)
{
lean_object* v_cs_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; 
v_cs_1945_ = lean_ctor_get(v_x_1944_, 0);
v___x_1946_ = lean_array_get_size(v_cs_1945_);
v___x_1947_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_1940_, v_auxDeclToFullName_1941_, v___x_1942_, v_givenNameView_1943_, v_cs_1945_, v___x_1946_);
return v___x_1947_;
}
else
{
lean_object* v_vs_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; 
v_vs_1948_ = lean_ctor_get(v_x_1944_, 0);
v___x_1949_ = lean_array_get_size(v_vs_1948_);
v___x_1950_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1940_, v_auxDeclToFullName_1941_, v___x_1942_, v_givenNameView_1943_, v_vs_1948_, v___x_1949_);
return v___x_1950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27___boxed(lean_object* v_givenName_1951_, lean_object* v_auxDeclToFullName_1952_, lean_object* v___x_1953_, lean_object* v_givenNameView_1954_, lean_object* v_x_1955_){
_start:
{
lean_object* v_res_1956_; 
v_res_1956_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1951_, v_auxDeclToFullName_1952_, v___x_1953_, v_givenNameView_1954_, v_x_1955_);
lean_dec_ref(v_x_1955_);
lean_dec(v_auxDeclToFullName_1952_);
lean_dec(v_givenName_1951_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg___boxed(lean_object* v_givenName_1957_, lean_object* v_auxDeclToFullName_1958_, lean_object* v___x_1959_, lean_object* v_givenNameView_1960_, lean_object* v_as_1961_, lean_object* v_i_1962_){
_start:
{
lean_object* v_res_1963_; 
v_res_1963_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_1957_, v_auxDeclToFullName_1958_, v___x_1959_, v_givenNameView_1960_, v_as_1961_, v_i_1962_);
lean_dec_ref(v_as_1961_);
lean_dec(v_auxDeclToFullName_1958_);
lean_dec(v_givenName_1957_);
return v_res_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(lean_object* v_givenName_1964_, lean_object* v_auxDeclToFullName_1965_, lean_object* v___x_1966_, lean_object* v_givenNameView_1967_, lean_object* v_t_1968_){
_start:
{
lean_object* v_root_1969_; lean_object* v_tail_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v_root_1969_ = lean_ctor_get(v_t_1968_, 0);
v_tail_1970_ = lean_ctor_get(v_t_1968_, 1);
v___x_1971_ = lean_array_get_size(v_tail_1970_);
lean_inc_ref(v_givenNameView_1967_);
lean_inc(v___x_1966_);
v___x_1972_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1964_, v_auxDeclToFullName_1965_, v___x_1966_, v_givenNameView_1967_, v_tail_1970_, v___x_1971_);
if (lean_obj_tag(v___x_1972_) == 0)
{
lean_object* v___x_1973_; 
v___x_1973_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1964_, v_auxDeclToFullName_1965_, v___x_1966_, v_givenNameView_1967_, v_root_1969_);
return v___x_1973_;
}
else
{
lean_dec_ref(v_givenNameView_1967_);
lean_dec(v___x_1966_);
return v___x_1972_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23___boxed(lean_object* v_givenName_1974_, lean_object* v_auxDeclToFullName_1975_, lean_object* v___x_1976_, lean_object* v_givenNameView_1977_, lean_object* v_t_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(v_givenName_1974_, v_auxDeclToFullName_1975_, v___x_1976_, v_givenNameView_1977_, v_t_1978_);
lean_dec_ref(v_t_1978_);
lean_dec(v_auxDeclToFullName_1975_);
lean_dec(v_givenName_1974_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(lean_object* v_localDecl_x3f_1980_, lean_object* v_givenName_1981_, lean_object* v_as_1982_, lean_object* v_i_1983_){
_start:
{
lean_object* v_zero_1984_; uint8_t v_isZero_1985_; 
v_zero_1984_ = lean_unsigned_to_nat(0u);
v_isZero_1985_ = lean_nat_dec_eq(v_i_1983_, v_zero_1984_);
if (v_isZero_1985_ == 1)
{
lean_object* v___x_1986_; 
lean_dec(v_i_1983_);
v___x_1986_ = lean_box(0);
return v___x_1986_;
}
else
{
lean_object* v_one_1987_; lean_object* v_n_1988_; lean_object* v___x_1989_; 
v_one_1987_ = lean_unsigned_to_nat(1u);
v_n_1988_ = lean_nat_sub(v_i_1983_, v_one_1987_);
lean_dec(v_i_1983_);
v___x_1989_ = lean_array_fget_borrowed(v_as_1982_, v_n_1988_);
if (lean_obj_tag(v___x_1989_) == 0)
{
v_i_1983_ = v_n_1988_;
goto _start;
}
else
{
lean_object* v_val_1991_; uint8_t v___x_1992_; 
v_val_1991_ = lean_ctor_get(v___x_1989_, 0);
v___x_1992_ = l_Lean_LocalDecl_isAuxDecl(v_val_1991_);
if (v___x_1992_ == 0)
{
if (lean_obj_tag(v_localDecl_x3f_1980_) == 0)
{
v_i_1983_ = v_n_1988_;
goto _start;
}
else
{
lean_dec(v_n_1988_);
lean_inc_ref(v_localDecl_x3f_1980_);
return v_localDecl_x3f_1980_;
}
}
else
{
lean_object* v___x_1994_; uint8_t v___x_1995_; 
v___x_1994_ = l_Lean_LocalDecl_userName(v_val_1991_);
v___x_1995_ = lean_name_eq(v___x_1994_, v_givenName_1981_);
lean_dec(v___x_1994_);
if (v___x_1995_ == 0)
{
v_i_1983_ = v_n_1988_;
goto _start;
}
else
{
lean_dec(v_n_1988_);
lean_inc_ref(v___x_1989_);
return v___x_1989_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg___boxed(lean_object* v_localDecl_x3f_1997_, lean_object* v_givenName_1998_, lean_object* v_as_1999_, lean_object* v_i_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_1997_, v_givenName_1998_, v_as_1999_, v_i_2000_);
lean_dec_ref(v_as_1999_);
lean_dec(v_givenName_1998_);
lean_dec(v_localDecl_x3f_1997_);
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(lean_object* v_localDecl_x3f_2002_, lean_object* v_givenName_2003_, lean_object* v_as_2004_, lean_object* v_i_2005_){
_start:
{
lean_object* v_zero_2006_; uint8_t v_isZero_2007_; 
v_zero_2006_ = lean_unsigned_to_nat(0u);
v_isZero_2007_ = lean_nat_dec_eq(v_i_2005_, v_zero_2006_);
if (v_isZero_2007_ == 1)
{
lean_object* v___x_2008_; 
lean_dec(v_i_2005_);
v___x_2008_ = lean_box(0);
return v___x_2008_;
}
else
{
lean_object* v_one_2009_; lean_object* v_n_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v_one_2009_ = lean_unsigned_to_nat(1u);
v_n_2010_ = lean_nat_sub(v_i_2005_, v_one_2009_);
lean_dec(v_i_2005_);
v___x_2011_ = lean_array_fget_borrowed(v_as_2004_, v_n_2010_);
v___x_2012_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_2002_, v_givenName_2003_, v___x_2011_);
if (lean_obj_tag(v___x_2012_) == 0)
{
v_i_2005_ = v_n_2010_;
goto _start;
}
else
{
lean_dec(v_n_2010_);
return v___x_2012_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(lean_object* v_localDecl_x3f_2014_, lean_object* v_givenName_2015_, lean_object* v_x_2016_){
_start:
{
if (lean_obj_tag(v_x_2016_) == 0)
{
lean_object* v_cs_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
v_cs_2017_ = lean_ctor_get(v_x_2016_, 0);
v___x_2018_ = lean_array_get_size(v_cs_2017_);
v___x_2019_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_2014_, v_givenName_2015_, v_cs_2017_, v___x_2018_);
return v___x_2019_;
}
else
{
lean_object* v_vs_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v_vs_2020_ = lean_ctor_get(v_x_2016_, 0);
v___x_2021_ = lean_array_get_size(v_vs_2020_);
v___x_2022_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_2014_, v_givenName_2015_, v_vs_2020_, v___x_2021_);
return v___x_2022_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30___boxed(lean_object* v_localDecl_x3f_2023_, lean_object* v_givenName_2024_, lean_object* v_x_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_2023_, v_givenName_2024_, v_x_2025_);
lean_dec_ref(v_x_2025_);
lean_dec(v_givenName_2024_);
lean_dec(v_localDecl_x3f_2023_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg___boxed(lean_object* v_localDecl_x3f_2027_, lean_object* v_givenName_2028_, lean_object* v_as_2029_, lean_object* v_i_2030_){
_start:
{
lean_object* v_res_2031_; 
v_res_2031_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_2027_, v_givenName_2028_, v_as_2029_, v_i_2030_);
lean_dec_ref(v_as_2029_);
lean_dec(v_givenName_2028_);
lean_dec(v_localDecl_x3f_2027_);
return v_res_2031_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(lean_object* v_localDecl_x3f_2032_, lean_object* v_givenName_2033_, lean_object* v_t_2034_){
_start:
{
lean_object* v_root_2035_; lean_object* v_tail_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
v_root_2035_ = lean_ctor_get(v_t_2034_, 0);
v_tail_2036_ = lean_ctor_get(v_t_2034_, 1);
v___x_2037_ = lean_array_get_size(v_tail_2036_);
v___x_2038_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_2032_, v_givenName_2033_, v_tail_2036_, v___x_2037_);
if (lean_obj_tag(v___x_2038_) == 0)
{
lean_object* v___x_2039_; 
v___x_2039_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_2032_, v_givenName_2033_, v_root_2035_);
return v___x_2039_;
}
else
{
return v___x_2038_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24___boxed(lean_object* v_localDecl_x3f_2040_, lean_object* v_givenName_2041_, lean_object* v_t_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(v_localDecl_x3f_2040_, v_givenName_2041_, v_t_2042_);
lean_dec_ref(v_t_2042_);
lean_dec(v_givenName_2041_);
lean_dec(v_localDecl_x3f_2040_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(lean_object* v_auxDeclToFullName_2044_, lean_object* v_currNamespace_2045_, lean_object* v_decls_2046_, lean_object* v_givenNameView_2047_){
_start:
{
lean_object* v_givenName_2048_; lean_object* v_localDecl_x3f_2049_; 
lean_inc_ref(v_givenNameView_2047_);
v_givenName_2048_ = l_Lean_MacroScopesView_review(v_givenNameView_2047_);
v_localDecl_x3f_2049_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(v_givenName_2048_, v_auxDeclToFullName_2044_, v_currNamespace_2045_, v_givenNameView_2047_, v_decls_2046_);
if (lean_obj_tag(v_localDecl_x3f_2049_) == 0)
{
lean_object* v___x_2050_; 
v___x_2050_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(v_localDecl_x3f_2049_, v_givenName_2048_, v_decls_2046_);
lean_dec(v_givenName_2048_);
return v___x_2050_;
}
else
{
lean_dec(v_givenName_2048_);
return v_localDecl_x3f_2049_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed(lean_object* v_auxDeclToFullName_2051_, lean_object* v_currNamespace_2052_, lean_object* v_decls_2053_, lean_object* v_givenNameView_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(v_auxDeclToFullName_2051_, v_currNamespace_2052_, v_decls_2053_, v_givenNameView_2054_);
lean_dec_ref(v_decls_2053_);
lean_dec(v_auxDeclToFullName_2051_);
return v_res_2055_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(lean_object* v_snd_2056_, lean_object* v_x_2057_){
_start:
{
if (lean_obj_tag(v_x_2057_) == 0)
{
uint8_t v___x_2058_; 
v___x_2058_ = 0;
return v___x_2058_;
}
else
{
lean_object* v_head_2059_; lean_object* v_tail_2060_; lean_object* v_snd_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; uint8_t v___x_2064_; 
v_head_2059_ = lean_ctor_get(v_x_2057_, 0);
v_tail_2060_ = lean_ctor_get(v_x_2057_, 1);
v_snd_2061_ = lean_ctor_get(v_head_2059_, 1);
v___x_2062_ = l_List_lengthTR___redArg(v_snd_2061_);
v___x_2063_ = l_List_lengthTR___redArg(v_snd_2056_);
v___x_2064_ = lean_nat_dec_lt(v___x_2062_, v___x_2063_);
lean_dec(v___x_2063_);
lean_dec(v___x_2062_);
if (v___x_2064_ == 0)
{
v_x_2057_ = v_tail_2060_;
goto _start;
}
else
{
return v___x_2064_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33___boxed(lean_object* v_snd_2066_, lean_object* v_x_2067_){
_start:
{
uint8_t v_res_2068_; lean_object* v_r_2069_; 
v_res_2068_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(v_snd_2066_, v_x_2067_);
lean_dec(v_x_2067_);
lean_dec(v_snd_2066_);
v_r_2069_ = lean_box(v_res_2068_);
return v_r_2069_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(lean_object* v_ref_2070_, lean_object* v_msgData_2071_, uint8_t v_severity_2072_, uint8_t v_isSilent_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; uint8_t v___y_2084_; uint8_t v___y_2085_; lean_object* v___y_2086_; lean_object* v_toCold_2087_; lean_object* v___y_2088_; lean_object* v___y_2117_; lean_object* v___y_2118_; uint8_t v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; uint8_t v___y_2122_; uint8_t v___y_2123_; lean_object* v___y_2124_; uint8_t v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; uint8_t v___y_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; lean_object* v___y_2150_; uint8_t v___y_2154_; uint8_t v___y_2155_; uint8_t v___x_2165_; uint8_t v___y_2167_; uint8_t v___x_2173_; 
v___x_2165_ = 2;
v___x_2173_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2072_, v___x_2165_);
if (v___x_2173_ == 0)
{
v___y_2167_ = v___x_2173_;
goto v___jp_2166_;
}
else
{
uint8_t v___x_2174_; 
lean_inc_ref(v_msgData_2071_);
v___x_2174_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2071_);
if (v___x_2174_ == 0)
{
v___y_2167_ = v___x_2174_;
goto v___jp_2166_;
}
else
{
lean_object* v___x_2175_; lean_object* v___x_2176_; 
lean_dec_ref(v_msgData_2071_);
v___x_2175_ = lean_box(0);
v___x_2176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2175_);
return v___x_2176_;
}
}
v___jp_2079_:
{
lean_object* v_currNamespace_2089_; lean_object* v_openDecls_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v_env_2095_; lean_object* v_nextMacroScope_2096_; lean_object* v_ngen_2097_; lean_object* v_auxDeclNGen_2098_; lean_object* v_traceState_2099_; lean_object* v_cache_2100_; lean_object* v_recordedDeps_2101_; lean_object* v_messages_2102_; lean_object* v_infoState_2103_; lean_object* v_snapshotTasks_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2115_; 
v_currNamespace_2089_ = lean_ctor_get(v_toCold_2087_, 4);
v_openDecls_2090_ = lean_ctor_get(v_toCold_2087_, 5);
lean_inc(v_openDecls_2090_);
lean_inc(v_currNamespace_2089_);
v___x_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2091_, 0, v_currNamespace_2089_);
lean_ctor_set(v___x_2091_, 1, v_openDecls_2090_);
v___x_2092_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_ctor_set(v___x_2092_, 1, v___y_2083_);
lean_inc_ref(v___y_2082_);
lean_inc_ref(v___y_2086_);
v___x_2093_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2093_, 0, v___y_2086_);
lean_ctor_set(v___x_2093_, 1, v___y_2081_);
lean_ctor_set(v___x_2093_, 2, v___y_2080_);
lean_ctor_set(v___x_2093_, 3, v___y_2082_);
lean_ctor_set(v___x_2093_, 4, v___x_2092_);
lean_ctor_set_uint8(v___x_2093_, sizeof(void*)*5, v___y_2085_);
lean_ctor_set_uint8(v___x_2093_, sizeof(void*)*5 + 1, v___y_2084_);
lean_ctor_set_uint8(v___x_2093_, sizeof(void*)*5 + 2, v_isSilent_2073_);
v___x_2094_ = lean_st_ref_take(v___y_2088_);
v_env_2095_ = lean_ctor_get(v___x_2094_, 0);
v_nextMacroScope_2096_ = lean_ctor_get(v___x_2094_, 1);
v_ngen_2097_ = lean_ctor_get(v___x_2094_, 2);
v_auxDeclNGen_2098_ = lean_ctor_get(v___x_2094_, 3);
v_traceState_2099_ = lean_ctor_get(v___x_2094_, 4);
v_cache_2100_ = lean_ctor_get(v___x_2094_, 5);
v_recordedDeps_2101_ = lean_ctor_get(v___x_2094_, 6);
v_messages_2102_ = lean_ctor_get(v___x_2094_, 7);
v_infoState_2103_ = lean_ctor_get(v___x_2094_, 8);
v_snapshotTasks_2104_ = lean_ctor_get(v___x_2094_, 9);
v_isSharedCheck_2115_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2106_ = v___x_2094_;
v_isShared_2107_ = v_isSharedCheck_2115_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_snapshotTasks_2104_);
lean_inc(v_infoState_2103_);
lean_inc(v_messages_2102_);
lean_inc(v_recordedDeps_2101_);
lean_inc(v_cache_2100_);
lean_inc(v_traceState_2099_);
lean_inc(v_auxDeclNGen_2098_);
lean_inc(v_ngen_2097_);
lean_inc(v_nextMacroScope_2096_);
lean_inc(v_env_2095_);
lean_dec(v___x_2094_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2115_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2111_; 
v___x_2108_ = lean_box(0);
v___x_2109_ = l_Lean_MessageLog_add(v___x_2093_, v_messages_2102_);
if (v_isShared_2107_ == 0)
{
lean_ctor_set(v___x_2106_, 7, v___x_2109_);
v___x_2111_ = v___x_2106_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_env_2095_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_nextMacroScope_2096_);
lean_ctor_set(v_reuseFailAlloc_2114_, 2, v_ngen_2097_);
lean_ctor_set(v_reuseFailAlloc_2114_, 3, v_auxDeclNGen_2098_);
lean_ctor_set(v_reuseFailAlloc_2114_, 4, v_traceState_2099_);
lean_ctor_set(v_reuseFailAlloc_2114_, 5, v_cache_2100_);
lean_ctor_set(v_reuseFailAlloc_2114_, 6, v_recordedDeps_2101_);
lean_ctor_set(v_reuseFailAlloc_2114_, 7, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2114_, 8, v_infoState_2103_);
lean_ctor_set(v_reuseFailAlloc_2114_, 9, v_snapshotTasks_2104_);
v___x_2111_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2112_ = lean_st_ref_put(v___y_2088_, v___x_2111_);
v___x_2113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2113_, 0, v___x_2108_);
return v___x_2113_;
}
}
}
v___jp_2116_:
{
lean_object* v_fileName_2125_; lean_object* v_fileMap_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v_a_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2142_; 
v_fileName_2125_ = lean_ctor_get(v___y_2120_, 0);
v_fileMap_2126_ = lean_ctor_get(v___y_2120_, 1);
v___x_2127_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2071_);
v___x_2128_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v___x_2127_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_);
v_a_2129_ = lean_ctor_get(v___x_2128_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___x_2128_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2131_ = v___x_2128_;
v_isShared_2132_ = v_isSharedCheck_2142_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_a_2129_);
lean_dec(v___x_2128_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2142_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
lean_inc_ref_n(v_fileMap_2126_, 2);
v___x_2133_ = l_Lean_FileMap_toPosition(v_fileMap_2126_, v___y_2121_);
lean_dec(v___y_2121_);
v___x_2134_ = l_Lean_FileMap_toPosition(v_fileMap_2126_, v___y_2124_);
lean_dec(v___y_2124_);
v___x_2135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2134_);
v___x_2136_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_2119_ == 0)
{
lean_del_object(v___x_2131_);
lean_dec_ref(v___y_2118_);
v___y_2080_ = v___x_2135_;
v___y_2081_ = v___x_2133_;
v___y_2082_ = v___x_2136_;
v___y_2083_ = v_a_2129_;
v___y_2084_ = v___y_2122_;
v___y_2085_ = v___y_2123_;
v___y_2086_ = v_fileName_2125_;
v_toCold_2087_ = v___y_2117_;
v___y_2088_ = v___y_2077_;
goto v___jp_2079_;
}
else
{
uint8_t v___x_2137_; 
lean_inc(v_a_2129_);
v___x_2137_ = l_Lean_MessageData_hasTag(v___y_2118_, v_a_2129_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2138_; lean_object* v___x_2140_; 
lean_dec_ref_known(v___x_2135_, 1);
lean_dec_ref(v___x_2133_);
lean_dec(v_a_2129_);
v___x_2138_ = lean_box(0);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v___x_2138_);
v___x_2140_ = v___x_2131_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
return v___x_2140_;
}
}
else
{
lean_del_object(v___x_2131_);
v___y_2080_ = v___x_2135_;
v___y_2081_ = v___x_2133_;
v___y_2082_ = v___x_2136_;
v___y_2083_ = v_a_2129_;
v___y_2084_ = v___y_2122_;
v___y_2085_ = v___y_2123_;
v___y_2086_ = v_fileName_2125_;
v_toCold_2087_ = v___y_2117_;
v___y_2088_ = v___y_2077_;
goto v___jp_2079_;
}
}
}
}
v___jp_2143_:
{
lean_object* v___x_2151_; 
v___x_2151_ = l_Lean_Syntax_getTailPos_x3f(v___y_2148_, v___y_2149_);
lean_dec(v___y_2148_);
if (lean_obj_tag(v___x_2151_) == 0)
{
lean_inc(v___y_2150_);
v___y_2117_ = v___y_2145_;
v___y_2118_ = v___y_2146_;
v___y_2119_ = v___y_2144_;
v___y_2120_ = v___y_2145_;
v___y_2121_ = v___y_2150_;
v___y_2122_ = v___y_2147_;
v___y_2123_ = v___y_2149_;
v___y_2124_ = v___y_2150_;
goto v___jp_2116_;
}
else
{
lean_object* v_val_2152_; 
v_val_2152_ = lean_ctor_get(v___x_2151_, 0);
lean_inc(v_val_2152_);
lean_dec_ref_known(v___x_2151_, 1);
v___y_2117_ = v___y_2145_;
v___y_2118_ = v___y_2146_;
v___y_2119_ = v___y_2144_;
v___y_2120_ = v___y_2145_;
v___y_2121_ = v___y_2150_;
v___y_2122_ = v___y_2147_;
v___y_2123_ = v___y_2149_;
v___y_2124_ = v_val_2152_;
goto v___jp_2116_;
}
}
v___jp_2153_:
{
lean_object* v_toCold_2156_; lean_object* v_ref_2157_; uint8_t v_suppressElabErrors_2158_; lean_object* v___x_2159_; lean_object* v___f_2160_; lean_object* v_ref_2161_; lean_object* v___x_2162_; 
v_toCold_2156_ = lean_ctor_get(v___y_2076_, 0);
v_ref_2157_ = lean_ctor_get(v___y_2076_, 2);
v_suppressElabErrors_2158_ = lean_ctor_get_uint8(v___y_2076_, sizeof(void*)*3 + 2);
v___x_2159_ = lean_box(v_suppressElabErrors_2158_);
v___f_2160_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2160_, 0, v___x_2159_);
v_ref_2161_ = l_Lean_replaceRef(v_ref_2070_, v_ref_2157_);
v___x_2162_ = l_Lean_Syntax_getPos_x3f(v_ref_2161_, v___y_2154_);
if (lean_obj_tag(v___x_2162_) == 0)
{
lean_object* v___x_2163_; 
v___x_2163_ = lean_unsigned_to_nat(0u);
v___y_2144_ = v_suppressElabErrors_2158_;
v___y_2145_ = v_toCold_2156_;
v___y_2146_ = v___f_2160_;
v___y_2147_ = v___y_2155_;
v___y_2148_ = v_ref_2161_;
v___y_2149_ = v___y_2154_;
v___y_2150_ = v___x_2163_;
goto v___jp_2143_;
}
else
{
lean_object* v_val_2164_; 
v_val_2164_ = lean_ctor_get(v___x_2162_, 0);
lean_inc(v_val_2164_);
lean_dec_ref_known(v___x_2162_, 1);
v___y_2144_ = v_suppressElabErrors_2158_;
v___y_2145_ = v_toCold_2156_;
v___y_2146_ = v___f_2160_;
v___y_2147_ = v___y_2155_;
v___y_2148_ = v_ref_2161_;
v___y_2149_ = v___y_2154_;
v___y_2150_ = v_val_2164_;
goto v___jp_2143_;
}
}
v___jp_2166_:
{
uint8_t v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = 1;
v___x_2169_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2072_, v___x_2168_);
if (v___x_2169_ == 0)
{
v___y_2154_ = v___y_2167_;
v___y_2155_ = v_severity_2072_;
goto v___jp_2153_;
}
else
{
lean_object* v___x_2170_; lean_object* v___x_2171_; uint8_t v___x_2172_; 
v___x_2170_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2076_);
v___x_2171_ = l_Lean_warningAsError;
v___x_2172_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2170_, v___x_2171_);
lean_dec_ref(v___x_2170_);
if (v___x_2172_ == 0)
{
v___y_2154_ = v___y_2167_;
v___y_2155_ = v_severity_2072_;
goto v___jp_2153_;
}
else
{
v___y_2154_ = v___y_2167_;
v___y_2155_ = v___x_2165_;
goto v___jp_2153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50___boxed(lean_object* v_ref_2177_, lean_object* v_msgData_2178_, lean_object* v_severity_2179_, lean_object* v_isSilent_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_){
_start:
{
uint8_t v_severity_boxed_2186_; uint8_t v_isSilent_boxed_2187_; lean_object* v_res_2188_; 
v_severity_boxed_2186_ = lean_unbox(v_severity_2179_);
v_isSilent_boxed_2187_ = lean_unbox(v_isSilent_2180_);
v_res_2188_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(v_ref_2177_, v_msgData_2178_, v_severity_boxed_2186_, v_isSilent_boxed_2187_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
lean_dec(v___y_2184_);
lean_dec_ref(v___y_2183_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v_ref_2177_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(lean_object* v_msgData_2189_, uint8_t v_severity_2190_, uint8_t v_isSilent_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
lean_object* v_ref_2197_; lean_object* v___x_2198_; 
v_ref_2197_ = lean_ctor_get(v___y_2194_, 2);
v___x_2198_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(v_ref_2197_, v_msgData_2189_, v_severity_2190_, v_isSilent_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47___boxed(lean_object* v_msgData_2199_, lean_object* v_severity_2200_, lean_object* v_isSilent_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
uint8_t v_severity_boxed_2207_; uint8_t v_isSilent_boxed_2208_; lean_object* v_res_2209_; 
v_severity_boxed_2207_ = lean_unbox(v_severity_2200_);
v_isSilent_boxed_2208_ = lean_unbox(v_isSilent_2201_);
v_res_2209_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(v_msgData_2199_, v_severity_boxed_2207_, v_isSilent_boxed_2208_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(lean_object* v_msgData_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
uint8_t v___x_2216_; uint8_t v___x_2217_; lean_object* v___x_2218_; 
v___x_2216_ = 1;
v___x_2217_ = 0;
v___x_2218_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(v_msgData_2210_, v___x_2216_, v___x_2217_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43___boxed(lean_object* v_msgData_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_){
_start:
{
lean_object* v_res_2225_; 
v_res_2225_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v_msgData_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
lean_dec(v___y_2223_);
lean_dec_ref(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(lean_object* v_opt_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v___x_2229_; uint8_t v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; 
v___x_2229_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2227_);
v___x_2230_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2229_, v_opt_2226_);
lean_dec_ref(v___x_2229_);
v___x_2231_ = lean_box(v___x_2230_);
v___x_2232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2232_, 0, v___x_2231_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg___boxed(lean_object* v_opt_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v_res_2236_; 
v_res_2236_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v_opt_2233_, v___y_2234_);
lean_dec_ref(v___y_2234_);
lean_dec_ref(v_opt_2233_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(lean_object* v_id_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v___x_2243_; lean_object* v_env_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v_a_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2266_; 
v___x_2243_ = lean_st_ref_get(v___y_2241_);
v_env_2244_ = lean_ctor_get(v___x_2243_, 0);
lean_inc_ref(v_env_2244_);
lean_dec(v___x_2243_);
v___x_2245_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_2246_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v___x_2245_, v___y_2240_);
v_a_2247_ = lean_ctor_get(v___x_2246_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v___x_2246_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2249_ = v___x_2246_;
v_isShared_2250_ = v_isSharedCheck_2266_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_a_2247_);
lean_dec(v___x_2246_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2266_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
uint8_t v_isExporting_2256_; 
v_isExporting_2256_ = lean_ctor_get_uint8(v_env_2244_, sizeof(void*)*13);
lean_dec_ref(v_env_2244_);
if (v_isExporting_2256_ == 0)
{
lean_dec(v_a_2247_);
lean_dec(v_id_2237_);
goto v___jp_2251_;
}
else
{
uint8_t v___x_2257_; 
v___x_2257_ = l_Lean_isPrivateName(v_id_2237_);
if (v___x_2257_ == 0)
{
lean_dec(v_a_2247_);
lean_dec(v_id_2237_);
goto v___jp_2251_;
}
else
{
uint8_t v___x_2258_; 
v___x_2258_ = lean_unbox(v_a_2247_);
lean_dec(v_a_2247_);
if (v___x_2258_ == 0)
{
lean_dec(v_id_2237_);
goto v___jp_2251_;
}
else
{
lean_object* v___x_2259_; uint8_t v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; 
lean_del_object(v___x_2249_);
v___x_2259_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1);
v___x_2260_ = 0;
v___x_2261_ = l_Lean_MessageData_ofConstName(v_id_2237_, v___x_2260_);
v___x_2262_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2259_);
lean_ctor_set(v___x_2262_, 1, v___x_2261_);
v___x_2263_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3);
v___x_2264_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2264_, 0, v___x_2262_);
lean_ctor_set(v___x_2264_, 1, v___x_2263_);
v___x_2265_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_2264_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
return v___x_2265_;
}
}
}
v___jp_2251_:
{
lean_object* v___x_2252_; lean_object* v___x_2254_; 
v___x_2252_ = lean_box(0);
if (v_isShared_2250_ == 0)
{
lean_ctor_set(v___x_2249_, 0, v___x_2252_);
v___x_2254_ = v___x_2249_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v___x_2252_);
v___x_2254_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
return v___x_2254_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39___boxed(lean_object* v_id_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(v_id_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_);
lean_dec(v___y_2271_);
lean_dec_ref(v___y_2270_);
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(lean_object* v_id_2274_, uint8_t v_enableLog_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_){
_start:
{
lean_object* v___x_2281_; lean_object* v_toCold_2282_; lean_object* v_env_2283_; lean_object* v_currNamespace_2284_; lean_object* v_openDecls_2285_; lean_object* v___x_2286_; lean_object* v_res_2287_; lean_object* v___x_2288_; 
v___x_2281_ = lean_st_ref_get(v___y_2279_);
v_toCold_2282_ = lean_ctor_get(v___y_2278_, 0);
v_env_2283_ = lean_ctor_get(v___x_2281_, 0);
lean_inc_ref(v_env_2283_);
lean_dec(v___x_2281_);
v_currNamespace_2284_ = lean_ctor_get(v_toCold_2282_, 4);
v_openDecls_2285_ = lean_ctor_get(v_toCold_2282_, 5);
v___x_2286_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2278_);
lean_inc(v_openDecls_2285_);
lean_inc(v_currNamespace_2284_);
v_res_2287_ = l_Lean_ResolveName_resolveGlobalName(v_env_2283_, v___x_2286_, v_currNamespace_2284_, v_openDecls_2285_, v_id_2274_);
lean_dec_ref(v___x_2286_);
lean_dec_ref(v_env_2283_);
v___x_2288_ = lean_st_ref_get(v___y_2279_);
if (v_enableLog_2275_ == 0)
{
lean_object* v___x_2289_; 
lean_dec(v___x_2288_);
v___x_2289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2289_, 0, v_res_2287_);
return v___x_2289_;
}
else
{
lean_object* v_env_2290_; uint8_t v_isExporting_2291_; 
v_env_2290_ = lean_ctor_get(v___x_2288_, 0);
lean_inc_ref(v_env_2290_);
lean_dec(v___x_2288_);
v_isExporting_2291_ = lean_ctor_get_uint8(v_env_2290_, sizeof(void*)*13);
lean_dec_ref(v_env_2290_);
if (v_isExporting_2291_ == 0)
{
lean_object* v___x_2292_; 
v___x_2292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2292_, 0, v_res_2287_);
return v___x_2292_;
}
else
{
lean_object* v___x_2293_; 
v___x_2293_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_res_2287_);
if (lean_obj_tag(v___x_2293_) == 1)
{
lean_object* v_val_2294_; lean_object* v_fst_2295_; lean_object* v___x_2296_; 
v_val_2294_ = lean_ctor_get(v___x_2293_, 0);
lean_inc(v_val_2294_);
lean_dec_ref_known(v___x_2293_, 1);
v_fst_2295_ = lean_ctor_get(v_val_2294_, 0);
lean_inc(v_fst_2295_);
lean_dec(v_val_2294_);
v___x_2296_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(v_fst_2295_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_);
if (lean_obj_tag(v___x_2296_) == 0)
{
lean_object* v___x_2298_; uint8_t v_isShared_2299_; uint8_t v_isSharedCheck_2303_; 
v_isSharedCheck_2303_ = !lean_is_exclusive(v___x_2296_);
if (v_isSharedCheck_2303_ == 0)
{
lean_object* v_unused_2304_; 
v_unused_2304_ = lean_ctor_get(v___x_2296_, 0);
lean_dec(v_unused_2304_);
v___x_2298_ = v___x_2296_;
v_isShared_2299_ = v_isSharedCheck_2303_;
goto v_resetjp_2297_;
}
else
{
lean_dec(v___x_2296_);
v___x_2298_ = lean_box(0);
v_isShared_2299_ = v_isSharedCheck_2303_;
goto v_resetjp_2297_;
}
v_resetjp_2297_:
{
lean_object* v___x_2301_; 
if (v_isShared_2299_ == 0)
{
lean_ctor_set(v___x_2298_, 0, v_res_2287_);
v___x_2301_ = v___x_2298_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2302_; 
v_reuseFailAlloc_2302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2302_, 0, v_res_2287_);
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
lean_object* v_a_2305_; lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2312_; 
lean_dec(v_res_2287_);
v_a_2305_ = lean_ctor_get(v___x_2296_, 0);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2296_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2307_ = v___x_2296_;
v_isShared_2308_ = v_isSharedCheck_2312_;
goto v_resetjp_2306_;
}
else
{
lean_inc(v_a_2305_);
lean_dec(v___x_2296_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2312_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
lean_object* v___x_2310_; 
if (v_isShared_2308_ == 0)
{
v___x_2310_ = v___x_2307_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v_a_2305_);
v___x_2310_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
return v___x_2310_;
}
}
}
}
else
{
lean_object* v___x_2313_; 
lean_dec(v___x_2293_);
v___x_2313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2313_, 0, v_res_2287_);
return v___x_2313_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32___boxed(lean_object* v_id_2314_, lean_object* v_enableLog_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
uint8_t v_enableLog_boxed_2321_; lean_object* v_res_2322_; 
v_enableLog_boxed_2321_ = lean_unbox(v_enableLog_2315_);
v_res_2322_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v_id_2314_, v_enableLog_boxed_2321_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_);
lean_dec(v___y_2319_);
lean_dec_ref(v___y_2318_);
lean_dec(v___y_2317_);
lean_dec_ref(v___y_2316_);
return v_res_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(lean_object* v_view_2323_, lean_object* v_findLocalDecl_x3f_2324_, lean_object* v_n_2325_, lean_object* v_projs_2326_, lean_object* v_auxDecl_x3f_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v_auxDecl_x3f_2341_; lean_object* v_imported_2372_; lean_object* v_ctx_2373_; lean_object* v_scopes_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; 
v_imported_2372_ = lean_ctor_get(v_view_2323_, 1);
v_ctx_2373_ = lean_ctor_get(v_view_2323_, 2);
v_scopes_2374_ = lean_ctor_get(v_view_2323_, 3);
lean_inc(v_scopes_2374_);
lean_inc(v_ctx_2373_);
lean_inc(v_imported_2372_);
lean_inc(v_n_2325_);
v___x_2375_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2375_, 0, v_n_2325_);
lean_ctor_set(v___x_2375_, 1, v_imported_2372_);
lean_ctor_set(v___x_2375_, 2, v_ctx_2373_);
lean_ctor_set(v___x_2375_, 3, v_scopes_2374_);
lean_inc_ref(v_findLocalDecl_x3f_2324_);
v___x_2376_ = lean_apply_1(v_findLocalDecl_x3f_2324_, v___x_2375_);
if (lean_obj_tag(v___x_2376_) == 1)
{
lean_object* v_val_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2392_; 
v_val_2377_ = lean_ctor_get(v___x_2376_, 0);
v_isSharedCheck_2392_ = !lean_is_exclusive(v___x_2376_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2379_ = v___x_2376_;
v_isShared_2380_ = v_isSharedCheck_2392_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_val_2377_);
lean_dec(v___x_2376_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2392_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
uint8_t v___x_2381_; 
v___x_2381_ = l_Lean_LocalDecl_isAuxDecl(v_val_2377_);
if (v___x_2381_ == 0)
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2385_; 
lean_dec(v_auxDecl_x3f_2327_);
lean_dec(v_n_2325_);
lean_dec_ref(v_findLocalDecl_x3f_2324_);
lean_dec_ref(v_view_2323_);
v___x_2382_ = l_Lean_LocalDecl_toExpr(v_val_2377_);
v___x_2383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2382_);
lean_ctor_set(v___x_2383_, 1, v_projs_2326_);
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 0, v___x_2383_);
v___x_2385_ = v___x_2379_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v___x_2383_);
v___x_2385_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
lean_object* v___x_2386_; 
v___x_2386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2385_);
return v___x_2386_;
}
}
else
{
if (lean_obj_tag(v_auxDecl_x3f_2327_) == 0)
{
lean_object* v___x_2388_; lean_object* v___x_2390_; 
lean_inc(v_projs_2326_);
v___x_2388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2388_, 0, v_val_2377_);
lean_ctor_set(v___x_2388_, 1, v_projs_2326_);
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 0, v___x_2388_);
v___x_2390_ = v___x_2379_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2388_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
v_auxDecl_x3f_2341_ = v___x_2390_;
goto v___jp_2340_;
}
}
else
{
lean_del_object(v___x_2379_);
lean_dec(v_val_2377_);
v_auxDecl_x3f_2341_ = v_auxDecl_x3f_2327_;
goto v___jp_2340_;
}
}
}
}
else
{
lean_dec(v___x_2376_);
v_auxDecl_x3f_2341_ = v_auxDecl_x3f_2327_;
goto v___jp_2340_;
}
v___jp_2333_:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2336_ = l_Lean_LocalDecl_toExpr(v___y_2335_);
v___x_2337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2336_);
lean_ctor_set(v___x_2337_, 1, v___y_2334_);
v___x_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2338_, 0, v___x_2337_);
v___x_2339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2338_);
return v___x_2339_;
}
v___jp_2340_:
{
if (lean_obj_tag(v_n_2325_) == 1)
{
lean_object* v_pre_2342_; lean_object* v_str_2343_; lean_object* v___x_2344_; 
v_pre_2342_ = lean_ctor_get(v_n_2325_, 0);
lean_inc(v_pre_2342_);
v_str_2343_ = lean_ctor_get(v_n_2325_, 1);
lean_inc_ref(v_str_2343_);
lean_dec_ref_known(v_n_2325_, 2);
v___x_2344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2344_, 0, v_str_2343_);
lean_ctor_set(v___x_2344_, 1, v_projs_2326_);
v_n_2325_ = v_pre_2342_;
v_projs_2326_ = v___x_2344_;
v_auxDecl_x3f_2327_ = v_auxDecl_x3f_2341_;
goto _start;
}
else
{
lean_dec(v_projs_2326_);
lean_dec(v_n_2325_);
lean_dec_ref(v_findLocalDecl_x3f_2324_);
if (lean_obj_tag(v_auxDecl_x3f_2341_) == 1)
{
lean_object* v_val_2346_; lean_object* v_fst_2347_; lean_object* v_snd_2348_; uint8_t v___x_2349_; 
v_val_2346_ = lean_ctor_get(v_auxDecl_x3f_2341_, 0);
lean_inc(v_val_2346_);
lean_dec_ref_known(v_auxDecl_x3f_2341_, 1);
v_fst_2347_ = lean_ctor_get(v_val_2346_, 0);
lean_inc(v_fst_2347_);
v_snd_2348_ = lean_ctor_get(v_val_2346_, 1);
lean_inc(v_snd_2348_);
lean_dec(v_val_2346_);
v___x_2349_ = l_List_isEmpty___redArg(v_snd_2348_);
if (v___x_2349_ == 0)
{
lean_object* v___x_2350_; lean_object* v___x_2351_; 
v___x_2350_ = l_Lean_MacroScopesView_review(v_view_2323_);
v___x_2351_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v___x_2350_, v___x_2349_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_);
if (lean_obj_tag(v___x_2351_) == 0)
{
lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2361_; 
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2361_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2361_ == 0)
{
v___x_2354_ = v___x_2351_;
v_isShared_2355_ = v_isSharedCheck_2361_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_dec(v___x_2351_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2361_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
uint8_t v___x_2356_; 
v___x_2356_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(v_snd_2348_, v_a_2352_);
lean_dec(v_a_2352_);
if (v___x_2356_ == 0)
{
lean_del_object(v___x_2354_);
v___y_2334_ = v_snd_2348_;
v___y_2335_ = v_fst_2347_;
goto v___jp_2333_;
}
else
{
lean_object* v___x_2357_; lean_object* v___x_2359_; 
lean_dec(v_snd_2348_);
lean_dec(v_fst_2347_);
v___x_2357_ = lean_box(0);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2357_);
v___x_2359_ = v___x_2354_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v___x_2357_);
v___x_2359_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
return v___x_2359_;
}
}
}
}
else
{
lean_object* v_a_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2369_; 
lean_dec(v_snd_2348_);
lean_dec(v_fst_2347_);
v_a_2362_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2369_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2364_ = v___x_2351_;
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_a_2362_);
lean_dec(v___x_2351_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2367_; 
if (v_isShared_2365_ == 0)
{
v___x_2367_ = v___x_2364_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_a_2362_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
return v___x_2367_;
}
}
}
}
else
{
lean_dec_ref(v_view_2323_);
v___y_2334_ = v_snd_2348_;
v___y_2335_ = v_fst_2347_;
goto v___jp_2333_;
}
}
else
{
lean_object* v___x_2370_; lean_object* v___x_2371_; 
lean_dec(v_auxDecl_x3f_2341_);
lean_dec_ref(v_view_2323_);
v___x_2370_ = lean_box(0);
v___x_2371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2370_);
return v___x_2371_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25___boxed(lean_object* v_view_2393_, lean_object* v_findLocalDecl_x3f_2394_, lean_object* v_n_2395_, lean_object* v_projs_2396_, lean_object* v_auxDecl_x3f_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_){
_start:
{
lean_object* v_res_2403_; 
v_res_2403_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(v_view_2393_, v_findLocalDecl_x3f_2394_, v_n_2395_, v_projs_2396_, v_auxDecl_x3f_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_);
lean_dec(v___y_2401_);
lean_dec_ref(v___y_2400_);
lean_dec(v___y_2399_);
lean_dec_ref(v___y_2398_);
return v_res_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object* v_view_2404_, lean_object* v_decls_2405_, lean_object* v_auxDeclToFullName_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_toCold_2412_; lean_object* v_currNamespace_2413_; lean_object* v_name_2414_; lean_object* v_findLocalDecl_x3f_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v_toCold_2412_ = lean_ctor_get(v___y_2409_, 0);
v_currNamespace_2413_ = lean_ctor_get(v_toCold_2412_, 4);
v_name_2414_ = lean_ctor_get(v_view_2404_, 0);
lean_inc(v_name_2414_);
lean_inc(v_currNamespace_2413_);
v_findLocalDecl_x3f_2415_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed), 4, 3);
lean_closure_set(v_findLocalDecl_x3f_2415_, 0, v_auxDeclToFullName_2406_);
lean_closure_set(v_findLocalDecl_x3f_2415_, 1, v_currNamespace_2413_);
lean_closure_set(v_findLocalDecl_x3f_2415_, 2, v_decls_2405_);
v___x_2416_ = lean_box(0);
v___x_2417_ = lean_box(0);
v___x_2418_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(v_view_2404_, v_findLocalDecl_x3f_2415_, v_name_2414_, v___x_2416_, v___x_2417_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_);
return v___x_2418_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object* v_view_2419_, lean_object* v_decls_2420_, lean_object* v_auxDeclToFullName_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_){
_start:
{
lean_object* v_res_2427_; 
v_res_2427_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v_view_2419_, v_decls_2420_, v_auxDeclToFullName_2421_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_);
lean_dec(v___y_2425_);
lean_dec_ref(v___y_2424_);
lean_dec(v___y_2423_);
lean_dec_ref(v___y_2422_);
return v_res_2427_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(lean_object* v_n_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
lean_object* v_lctx_2434_; lean_object* v_decls_2435_; lean_object* v_auxDeclToFullName_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; 
v_lctx_2434_ = lean_ctor_get(v___y_2429_, 2);
v_decls_2435_ = lean_ctor_get(v_lctx_2434_, 1);
v_auxDeclToFullName_2436_ = lean_ctor_get(v_lctx_2434_, 2);
v___x_2437_ = l_Lean_extractMacroScopes(v_n_2428_);
lean_inc(v_auxDeclToFullName_2436_);
lean_inc_ref(v_decls_2435_);
v___x_2438_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v___x_2437_, v_decls_2435_, v_auxDeclToFullName_2436_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___boxed(lean_object* v_n_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_){
_start:
{
lean_object* v_res_2445_; 
v_res_2445_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_);
lean_dec(v___y_2443_);
lean_dec_ref(v___y_2442_);
lean_dec(v___y_2441_);
lean_dec_ref(v___y_2440_);
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(uint8_t v___x_2446_, lean_object* v_n_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_){
_start:
{
lean_object* v___x_2453_; 
v___x_2453_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_);
if (lean_obj_tag(v___x_2453_) == 0)
{
lean_object* v_a_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2467_; 
v_a_2454_ = lean_ctor_get(v___x_2453_, 0);
v_isSharedCheck_2467_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2467_ == 0)
{
v___x_2456_ = v___x_2453_;
v_isShared_2457_ = v_isSharedCheck_2467_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_a_2454_);
lean_dec(v___x_2453_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2467_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
if (lean_obj_tag(v_a_2454_) == 0)
{
uint8_t v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2461_; 
v___x_2458_ = 1;
v___x_2459_ = lean_box(v___x_2458_);
if (v_isShared_2457_ == 0)
{
lean_ctor_set(v___x_2456_, 0, v___x_2459_);
v___x_2461_ = v___x_2456_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v___x_2459_);
v___x_2461_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
return v___x_2461_;
}
}
else
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
lean_dec_ref_known(v_a_2454_, 1);
v___x_2463_ = lean_box(v___x_2446_);
if (v_isShared_2457_ == 0)
{
lean_ctor_set(v___x_2456_, 0, v___x_2463_);
v___x_2465_ = v___x_2456_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v___x_2463_);
v___x_2465_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
return v___x_2465_;
}
}
}
}
else
{
lean_object* v_a_2468_; lean_object* v___x_2470_; uint8_t v_isShared_2471_; uint8_t v_isSharedCheck_2475_; 
v_a_2468_ = lean_ctor_get(v___x_2453_, 0);
v_isSharedCheck_2475_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2475_ == 0)
{
v___x_2470_ = v___x_2453_;
v_isShared_2471_ = v_isSharedCheck_2475_;
goto v_resetjp_2469_;
}
else
{
lean_inc(v_a_2468_);
lean_dec(v___x_2453_);
v___x_2470_ = lean_box(0);
v_isShared_2471_ = v_isSharedCheck_2475_;
goto v_resetjp_2469_;
}
v_resetjp_2469_:
{
lean_object* v___x_2473_; 
if (v_isShared_2471_ == 0)
{
v___x_2473_ = v___x_2470_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v_a_2468_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed(lean_object* v___x_2476_, lean_object* v_n_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_){
_start:
{
uint8_t v___x_48201__boxed_2483_; lean_object* v_res_2484_; 
v___x_48201__boxed_2483_ = lean_unbox(v___x_2476_);
v_res_2484_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(v___x_48201__boxed_2483_, v_n_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_);
lean_dec(v___y_2481_);
lean_dec_ref(v___y_2480_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object* v_n_u2080_2488_, uint8_t v_fullNames_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_){
_start:
{
uint8_t v___x_2495_; lean_object* v___f_2496_; lean_object* v___x_2497_; 
v___x_2495_ = 0;
v___f_2496_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0));
v___x_2497_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_2488_, v_fullNames_2489_, v___x_2495_, v___f_2496_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_);
return v___x_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object* v_n_u2080_2498_, lean_object* v_fullNames_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_){
_start:
{
uint8_t v_fullNames_boxed_2505_; lean_object* v_res_2506_; 
v_fullNames_boxed_2505_ = lean_unbox(v_fullNames_2499_);
v_res_2506_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_n_u2080_2498_, v_fullNames_boxed_2505_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_);
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
return v_res_2506_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2508_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2509_ = l_Lean_stringToMessageData(v___x_2508_);
return v___x_2509_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2513_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2514_ = l_Lean_MessageData_ofFormat(v___x_2513_);
return v___x_2514_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2516_; lean_object* v___x_2517_; 
v___x_2516_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2517_ = l_Lean_stringToMessageData(v___x_2516_);
return v___x_2517_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2519_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2520_ = l_Lean_stringToMessageData(v___x_2519_);
return v___x_2520_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2522_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2523_ = l_Lean_stringToMessageData(v___x_2522_);
return v___x_2523_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2528_ = l_Lean_MessageData_ofFormat(v___x_2527_);
return v___x_2528_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2529_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2530_ = l_Lean_MessageData_hint_x27(v___x_2529_);
return v___x_2530_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2532_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2533_ = l_Lean_stringToMessageData(v___x_2532_);
return v___x_2533_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; 
v___x_2537_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2538_ = l_Lean_MessageData_ofFormat(v___x_2537_);
return v___x_2538_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; 
v___x_2545_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2546_ = l_Lean_MessageData_ofFormat(v___x_2545_);
return v___x_2546_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2547_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2547_);
return v___x_2548_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; 
v___x_2549_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_2550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2549_);
return v___x_2550_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v___x_2551_ = lean_box(1);
v___x_2552_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2553_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2554_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2553_);
lean_ctor_set(v___x_2554_, 1, v___x_2552_);
lean_ctor_set(v___x_2554_, 2, v___x_2551_);
return v___x_2554_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2557_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2558_ = lean_unsigned_to_nat(0u);
v___x_2559_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2559_, 0, v___x_2558_);
lean_ctor_set(v___x_2559_, 1, v___x_2558_);
lean_ctor_set(v___x_2559_, 2, v___x_2558_);
lean_ctor_set(v___x_2559_, 3, v___x_2558_);
lean_ctor_set(v___x_2559_, 4, v___x_2557_);
lean_ctor_set(v___x_2559_, 5, v___x_2557_);
lean_ctor_set(v___x_2559_, 6, v___x_2557_);
lean_ctor_set(v___x_2559_, 7, v___x_2557_);
lean_ctor_set(v___x_2559_, 8, v___x_2557_);
lean_ctor_set(v___x_2559_, 9, v___x_2557_);
lean_ctor_set(v___x_2559_, 10, v___x_2557_);
return v___x_2559_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2560_; 
v___x_2560_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v___x_2560_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2562_, 0, v___x_2561_);
lean_ctor_set(v___x_2562_, 1, v___x_2561_);
return v___x_2562_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2563_ = lean_unsigned_to_nat(0u);
v___x_2564_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2565_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2564_);
lean_ctor_set(v___x_2565_, 1, v___x_2564_);
lean_ctor_set(v___x_2565_, 2, v___x_2563_);
return v___x_2565_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2566_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2566_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
return v___x_2567_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2568_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2569_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2570_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2571_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2572_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2573_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2574_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2573_);
lean_ctor_set(v___x_2574_, 1, v___x_2572_);
lean_ctor_set(v___x_2574_, 2, v___x_2571_);
lean_ctor_set(v___x_2574_, 3, v___x_2572_);
lean_ctor_set(v___x_2574_, 4, v___x_2572_);
lean_ctor_set(v___x_2574_, 5, v___x_2572_);
lean_ctor_set(v___x_2574_, 6, v___x_2570_);
lean_ctor_set(v___x_2574_, 7, v___x_2569_);
lean_ctor_set(v___x_2574_, 8, v___x_2568_);
return v___x_2574_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2575_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2575_);
lean_ctor_set(v___x_2576_, 1, v___x_2575_);
lean_ctor_set(v___x_2576_, 2, v___x_2575_);
lean_ctor_set(v___x_2576_, 3, v___x_2575_);
lean_ctor_set(v___x_2576_, 4, v___x_2575_);
return v___x_2576_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2580_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2581_ = l_Lean_MessageData_ofFormat(v___x_2580_);
return v___x_2581_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2583_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2584_ = l_Lean_stringToMessageData(v___x_2583_);
return v___x_2584_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; 
v___x_2586_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2587_ = l_Lean_stringToMessageData(v___x_2586_);
return v___x_2587_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2590_ = l_Lean_stringToMessageData(v___x_2589_);
return v___x_2590_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___x_2592_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2593_ = l_Lean_stringToMessageData(v___x_2592_);
return v___x_2593_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; 
v___x_2595_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2596_ = l_Lean_stringToMessageData(v___x_2595_);
return v___x_2596_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2598_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2599_ = l_Lean_stringToMessageData(v___x_2598_);
return v___x_2599_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2601_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2602_ = l_Lean_stringToMessageData(v___x_2601_);
return v___x_2602_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; 
v___x_2604_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2605_ = l_Lean_stringToMessageData(v___x_2604_);
return v___x_2605_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2607_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2608_ = l_Lean_stringToMessageData(v___x_2607_);
return v___x_2608_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
v___x_2610_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2611_ = l_Lean_stringToMessageData(v___x_2610_);
return v___x_2611_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2613_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2614_ = l_Lean_stringToMessageData(v___x_2613_);
return v___x_2614_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2616_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2617_ = l_Lean_stringToMessageData(v___x_2616_);
return v___x_2617_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2619_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2620_ = l_Lean_stringToMessageData(v___x_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v___x_2621_, lean_object* v___x_2622_, lean_object* v___f_2623_, uint8_t v___x_2624_, lean_object* v___x_2625_, lean_object* v___x_2626_, lean_object* v_a_2627_, lean_object* v_declName_2628_, lean_object* v_stx_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_){
_start:
{
lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v_hint_2724_; lean_object* v___y_2725_; lean_object* v___y_2726_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___x_2758_; uint8_t v___x_2759_; 
v___x_2758_ = l_Lean_Name_mkStr2(v___x_2621_, v___x_2622_);
lean_inc(v_stx_2629_);
v___x_2759_ = l_Lean_Syntax_isOfKind(v_stx_2629_, v___x_2758_);
lean_dec(v___x_2758_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; lean_object* v___x_2761_; 
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___x_2760_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2761_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2760_, v___y_2630_, v___y_2631_);
return v___x_2761_;
}
else
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v_val_2773_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v___y_2818_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v_msg_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v_a_3033_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3053_; lean_object* v_since_x3f_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v_typeChanged_x3f_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3089_; lean_object* v_text_x3f_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; lean_object* v_id_x3f_3103_; lean_object* v___y_3104_; lean_object* v___y_3105_; lean_object* v___x_3115_; uint8_t v___x_3116_; 
v___x_2762_ = lean_unsigned_to_nat(0u);
v___x_2763_ = lean_unsigned_to_nat(1u);
v___x_3115_ = l_Lean_Syntax_getArg(v_stx_2629_, v___x_2763_);
v___x_3116_ = l_Lean_Syntax_isNone(v___x_3115_);
if (v___x_3116_ == 0)
{
uint8_t v___x_3117_; 
lean_inc(v___x_3115_);
v___x_3117_ = l_Lean_Syntax_matchesNull(v___x_3115_, v___x_2763_);
if (v___x_3117_ == 0)
{
lean_object* v___x_3118_; lean_object* v___x_3119_; 
lean_dec(v___x_3115_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___x_3118_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3119_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3118_, v___y_2630_, v___y_2631_);
return v___x_3119_;
}
else
{
lean_object* v___x_3120_; lean_object* v___x_3121_; 
v___x_3120_ = l_Lean_Syntax_getArg(v___x_3115_, v___x_2762_);
lean_dec(v___x_3115_);
v___x_3121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3121_, 0, v___x_3120_);
v_id_x3f_3103_ = v___x_3121_;
v___y_3104_ = v___y_2630_;
v___y_3105_ = v___y_2631_;
goto v___jp_3102_;
}
}
else
{
lean_object* v___x_3122_; 
lean_dec(v___x_3115_);
v___x_3122_ = lean_box(0);
v_id_x3f_3103_ = v___x_3122_;
v___y_3104_ = v___y_2630_;
v___y_3105_ = v___y_2631_;
goto v___jp_3102_;
}
v___jp_2764_:
{
lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; uint8_t v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; 
v___x_2774_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2775_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2776_ = lean_box(0);
v___x_2777_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2778_, 0, v___f_2623_);
v___x_2779_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2779_, 0, v___x_2775_);
lean_ctor_set(v___x_2779_, 1, v___x_2776_);
lean_ctor_set(v___x_2779_, 2, v___x_2776_);
lean_ctor_set(v___x_2779_, 3, v___x_2776_);
lean_ctor_set(v___x_2779_, 4, v___x_2777_);
lean_ctor_set(v___x_2779_, 5, v___x_2778_);
lean_inc(v_val_2773_);
v___x_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2780_, 0, v_val_2773_);
lean_ctor_set(v___x_2780_, 1, v_val_2773_);
v___x_2781_ = l_Lean_Syntax_ofRange(v___x_2780_, v___x_2759_);
v___x_2782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2782_, 0, v___x_2781_);
v___x_2783_ = 4;
v___x_2784_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2784_, 0, v___x_2779_);
lean_ctor_set(v___x_2784_, 1, v___x_2782_);
lean_ctor_set(v___x_2784_, 2, v___x_2776_);
lean_ctor_set_uint8(v___x_2784_, sizeof(void*)*3, v___x_2783_);
v___x_2785_ = lean_mk_empty_array_with_capacity(v___x_2763_);
v___x_2786_ = lean_array_push(v___x_2785_, v___x_2784_);
v___x_2787_ = l_Lean_MessageData_hint(v___x_2774_, v___x_2786_, v___x_2776_, v___x_2776_, v___x_2624_, v___y_2771_, v___y_2766_);
lean_dec_ref(v___x_2786_);
if (lean_obj_tag(v___x_2787_) == 0)
{
lean_object* v_a_2788_; 
v_a_2788_ = lean_ctor_get(v___x_2787_, 0);
lean_inc(v_a_2788_);
lean_dec_ref_known(v___x_2787_, 1);
v___y_2718_ = v___y_2765_;
v___y_2719_ = v___y_2767_;
v___y_2720_ = v___y_2768_;
v___y_2721_ = v___y_2769_;
v___y_2722_ = v___y_2770_;
v___y_2723_ = v___y_2772_;
v_hint_2724_ = v_a_2788_;
v___y_2725_ = v___y_2771_;
v___y_2726_ = v___y_2766_;
goto v___jp_2717_;
}
else
{
lean_object* v_a_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2796_; 
lean_dec(v___y_2772_);
lean_dec(v___y_2770_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2767_);
lean_dec(v___y_2765_);
lean_dec(v_stx_2629_);
v_a_2789_ = lean_ctor_get(v___x_2787_, 0);
v_isSharedCheck_2796_ = !lean_is_exclusive(v___x_2787_);
if (v_isSharedCheck_2796_ == 0)
{
v___x_2791_ = v___x_2787_;
v_isShared_2792_ = v_isSharedCheck_2796_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_a_2789_);
lean_dec(v___x_2787_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2796_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___x_2794_; 
if (v_isShared_2792_ == 0)
{
v___x_2794_ = v___x_2791_;
goto v_reusejp_2793_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v_a_2789_);
v___x_2794_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2793_;
}
v_reusejp_2793_:
{
return v___x_2794_;
}
}
}
}
v___jp_2797_:
{
if (lean_obj_tag(v___y_2805_) == 0)
{
lean_dec_ref(v___f_2623_);
v___y_2749_ = v___y_2799_;
v___y_2750_ = v___y_2798_;
v___y_2751_ = v___y_2800_;
v___y_2752_ = v___y_2801_;
v___y_2753_ = v___y_2802_;
v___y_2754_ = v___y_2804_;
v___y_2755_ = v___y_2803_;
v___y_2756_ = v___y_2805_;
goto v___jp_2748_;
}
else
{
lean_object* v_val_2806_; lean_object* v___x_2807_; 
v_val_2806_ = lean_ctor_get(v___y_2805_, 0);
v___x_2807_ = l_Lean_Syntax_getTailPos_x3f(v_val_2806_, v___x_2759_);
if (lean_obj_tag(v___x_2807_) == 1)
{
lean_object* v_val_2808_; 
v_val_2808_ = lean_ctor_get(v___x_2807_, 0);
lean_inc(v_val_2808_);
lean_dec_ref_known(v___x_2807_, 1);
v___y_2765_ = v___y_2799_;
v___y_2766_ = v___y_2798_;
v___y_2767_ = v___y_2800_;
v___y_2768_ = v___y_2801_;
v___y_2769_ = v___y_2802_;
v___y_2770_ = v___y_2804_;
v___y_2771_ = v___y_2803_;
v___y_2772_ = v___y_2805_;
v_val_2773_ = v_val_2808_;
goto v___jp_2764_;
}
else
{
lean_dec(v___x_2807_);
lean_dec_ref(v___f_2623_);
v___y_2749_ = v___y_2799_;
v___y_2750_ = v___y_2798_;
v___y_2751_ = v___y_2800_;
v___y_2752_ = v___y_2801_;
v___y_2753_ = v___y_2802_;
v___y_2754_ = v___y_2804_;
v___y_2755_ = v___y_2803_;
v___y_2756_ = v___y_2805_;
goto v___jp_2748_;
}
}
}
v___jp_2809_:
{
lean_object* v___x_2819_; 
v___x_2819_ = l_Lean_Environment_findConstVal_x3f(v___y_2814_, v_declName_2628_, v___x_2624_);
lean_dec(v_declName_2628_);
if (lean_obj_tag(v___x_2819_) == 1)
{
lean_object* v_val_2820_; lean_object* v___x_2821_; 
v_val_2820_ = lean_ctor_get(v___x_2819_, 0);
lean_inc(v_val_2820_);
lean_dec_ref_known(v___x_2819_, 1);
v___x_2821_ = l_Lean_Environment_findConstVal_x3f(v___y_2814_, v___y_2810_, v___x_2624_);
lean_dec(v___y_2810_);
lean_dec_ref(v___y_2814_);
if (lean_obj_tag(v___x_2821_) == 1)
{
lean_object* v_val_2822_; uint8_t v___x_2823_; uint8_t v___x_2824_; uint8_t v___x_2825_; lean_object* v___x_2826_; uint64_t v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v_val_2822_ = lean_ctor_get(v___x_2821_, 0);
lean_inc(v_val_2822_);
lean_dec_ref_known(v___x_2821_, 1);
v___x_2823_ = 1;
v___x_2824_ = 0;
v___x_2825_ = 2;
v___x_2826_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2826_, 0, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 1, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 2, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 3, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 4, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 5, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 6, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 7, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 8, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 9, v___x_2823_);
lean_ctor_set_uint8(v___x_2826_, 10, v___x_2824_);
lean_ctor_set_uint8(v___x_2826_, 11, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 12, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 13, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 14, v___x_2825_);
lean_ctor_set_uint8(v___x_2826_, 15, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 16, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 17, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 18, v___x_2759_);
lean_ctor_set_uint8(v___x_2826_, 19, v___x_2624_);
lean_ctor_set_uint8(v___x_2826_, 20, v___x_2759_);
v___x_2827_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2826_);
v___x_2828_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2828_, 0, v___x_2826_);
lean_ctor_set_uint64(v___x_2828_, sizeof(void*)*1, v___x_2827_);
v___x_2829_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2830_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2831_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2832_ = lean_box(0);
lean_inc(v___x_2625_);
v___x_2833_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2833_, 0, v___x_2828_);
lean_ctor_set(v___x_2833_, 1, v___x_2625_);
lean_ctor_set(v___x_2833_, 2, v___x_2830_);
lean_ctor_set(v___x_2833_, 3, v___x_2831_);
lean_ctor_set(v___x_2833_, 4, v___x_2832_);
lean_ctor_set(v___x_2833_, 5, v___x_2762_);
lean_ctor_set(v___x_2833_, 6, v___x_2832_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*7, v___x_2624_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*7 + 1, v___x_2624_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*7 + 2, v___x_2624_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*7 + 3, v___x_2759_);
v___x_2834_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2835_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2836_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2837_, 0, v___x_2834_);
lean_ctor_set(v___x_2837_, 1, v___x_2835_);
lean_ctor_set(v___x_2837_, 2, v___x_2625_);
lean_ctor_set(v___x_2837_, 3, v___x_2829_);
lean_ctor_set(v___x_2837_, 4, v___x_2836_);
v___x_2838_ = lean_st_mk_ref(v___x_2837_);
v___x_2839_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_2820_, v_val_2822_, v___x_2833_, v___x_2838_, v___y_2817_, v___y_2818_);
lean_dec_ref_known(v___x_2833_, 7);
if (lean_obj_tag(v___x_2839_) == 0)
{
lean_object* v_a_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v_a_2840_ = lean_ctor_get(v___x_2839_, 0);
lean_inc(v_a_2840_);
lean_dec_ref_known(v___x_2839_, 1);
v___x_2841_ = lean_st_ref_get(v___x_2838_);
lean_dec(v___x_2838_);
lean_dec(v___x_2841_);
v___x_2842_ = lean_unbox(v_a_2840_);
lean_dec(v_a_2840_);
if (v___x_2842_ == 0)
{
if (lean_obj_tag(v___y_2816_) == 0)
{
if (lean_obj_tag(v___y_2813_) == 0)
{
v___y_2798_ = v___y_2818_;
v___y_2799_ = v___y_2811_;
v___y_2800_ = v_val_2822_;
v___y_2801_ = v___y_2812_;
v___y_2802_ = v_val_2820_;
v___y_2803_ = v___y_2817_;
v___y_2804_ = v___y_2813_;
v___y_2805_ = v___y_2815_;
goto v___jp_2797_;
}
else
{
lean_object* v_val_2843_; lean_object* v___x_2844_; 
v_val_2843_ = lean_ctor_get(v___y_2813_, 0);
v___x_2844_ = l_Lean_Syntax_getTailPos_x3f(v_val_2843_, v___x_2759_);
if (lean_obj_tag(v___x_2844_) == 0)
{
v___y_2798_ = v___y_2818_;
v___y_2799_ = v___y_2811_;
v___y_2800_ = v_val_2822_;
v___y_2801_ = v___y_2812_;
v___y_2802_ = v_val_2820_;
v___y_2803_ = v___y_2817_;
v___y_2804_ = v___y_2813_;
v___y_2805_ = v___y_2815_;
goto v___jp_2797_;
}
else
{
lean_object* v_val_2845_; 
v_val_2845_ = lean_ctor_get(v___x_2844_, 0);
lean_inc(v_val_2845_);
lean_dec_ref_known(v___x_2844_, 1);
v___y_2765_ = v___y_2811_;
v___y_2766_ = v___y_2818_;
v___y_2767_ = v_val_2822_;
v___y_2768_ = v___y_2812_;
v___y_2769_ = v_val_2820_;
v___y_2770_ = v___y_2813_;
v___y_2771_ = v___y_2817_;
v___y_2772_ = v___y_2815_;
v_val_2773_ = v_val_2845_;
goto v___jp_2764_;
}
}
}
else
{
lean_dec_ref_known(v___y_2816_, 1);
lean_dec(v_val_2822_);
lean_dec(v_val_2820_);
lean_dec_ref(v___f_2623_);
v___y_2701_ = v___y_2811_;
v___y_2702_ = v___y_2812_;
v___y_2703_ = v___y_2813_;
v___y_2704_ = v___y_2815_;
v___y_2705_ = v___y_2817_;
v___y_2706_ = v___y_2818_;
goto v___jp_2700_;
}
}
else
{
lean_dec(v_val_2822_);
lean_dec(v_val_2820_);
lean_dec_ref(v___f_2623_);
if (lean_obj_tag(v___y_2816_) == 0)
{
v___y_2701_ = v___y_2811_;
v___y_2702_ = v___y_2812_;
v___y_2703_ = v___y_2813_;
v___y_2704_ = v___y_2815_;
v___y_2705_ = v___y_2817_;
v___y_2706_ = v___y_2818_;
goto v___jp_2700_;
}
else
{
lean_object* v___x_2846_; lean_object* v___x_2847_; 
lean_dec_ref_known(v___y_2816_, 1);
v___x_2846_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2847_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2846_, v___y_2817_, v___y_2818_);
if (lean_obj_tag(v___x_2847_) == 0)
{
lean_dec_ref_known(v___x_2847_, 1);
v___y_2701_ = v___y_2811_;
v___y_2702_ = v___y_2812_;
v___y_2703_ = v___y_2813_;
v___y_2704_ = v___y_2815_;
v___y_2705_ = v___y_2817_;
v___y_2706_ = v___y_2818_;
goto v___jp_2700_;
}
else
{
lean_object* v_a_2848_; lean_object* v___x_2850_; uint8_t v_isShared_2851_; uint8_t v_isSharedCheck_2855_; 
lean_dec(v___y_2815_);
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec(v_stx_2629_);
v_a_2848_ = lean_ctor_get(v___x_2847_, 0);
v_isSharedCheck_2855_ = !lean_is_exclusive(v___x_2847_);
if (v_isSharedCheck_2855_ == 0)
{
v___x_2850_ = v___x_2847_;
v_isShared_2851_ = v_isSharedCheck_2855_;
goto v_resetjp_2849_;
}
else
{
lean_inc(v_a_2848_);
lean_dec(v___x_2847_);
v___x_2850_ = lean_box(0);
v_isShared_2851_ = v_isSharedCheck_2855_;
goto v_resetjp_2849_;
}
v_resetjp_2849_:
{
lean_object* v___x_2853_; 
if (v_isShared_2851_ == 0)
{
v___x_2853_ = v___x_2850_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_a_2848_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
return v___x_2853_;
}
}
}
}
}
}
else
{
lean_object* v_a_2856_; lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2863_; 
lean_dec(v___x_2838_);
lean_dec(v_val_2822_);
lean_dec(v_val_2820_);
lean_dec(v___y_2816_);
lean_dec(v___y_2815_);
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec(v_stx_2629_);
lean_dec_ref(v___f_2623_);
v_a_2856_ = lean_ctor_get(v___x_2839_, 0);
v_isSharedCheck_2863_ = !lean_is_exclusive(v___x_2839_);
if (v_isSharedCheck_2863_ == 0)
{
v___x_2858_ = v___x_2839_;
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
else
{
lean_inc(v_a_2856_);
lean_dec(v___x_2839_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
lean_object* v___x_2861_; 
if (v_isShared_2859_ == 0)
{
v___x_2861_ = v___x_2858_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_a_2856_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
return v___x_2861_;
}
}
}
}
else
{
lean_dec(v___x_2821_);
lean_dec(v_val_2820_);
lean_dec(v___y_2816_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___y_2701_ = v___y_2811_;
v___y_2702_ = v___y_2812_;
v___y_2703_ = v___y_2813_;
v___y_2704_ = v___y_2815_;
v___y_2705_ = v___y_2817_;
v___y_2706_ = v___y_2818_;
goto v___jp_2700_;
}
}
else
{
lean_dec(v___x_2819_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2814_);
lean_dec(v___y_2810_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___y_2701_ = v___y_2811_;
v___y_2702_ = v___y_2812_;
v___y_2703_ = v___y_2813_;
v___y_2704_ = v___y_2815_;
v___y_2705_ = v___y_2817_;
v___y_2706_ = v___y_2818_;
goto v___jp_2700_;
}
}
v___jp_2864_:
{
lean_object* v___x_2875_; 
v___x_2875_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msg_2872_, v___y_2873_, v___y_2874_);
if (lean_obj_tag(v___x_2875_) == 0)
{
lean_dec_ref_known(v___x_2875_, 1);
v___y_2810_ = v___y_2865_;
v___y_2811_ = v___y_2866_;
v___y_2812_ = v___y_2867_;
v___y_2813_ = v___y_2869_;
v___y_2814_ = v___y_2868_;
v___y_2815_ = v___y_2870_;
v___y_2816_ = v___y_2871_;
v___y_2817_ = v___y_2873_;
v___y_2818_ = v___y_2874_;
goto v___jp_2809_;
}
else
{
lean_object* v_a_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2883_; 
lean_dec(v___y_2871_);
lean_dec(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2868_);
lean_dec(v___y_2867_);
lean_dec(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v_a_2876_ = lean_ctor_get(v___x_2875_, 0);
v_isSharedCheck_2883_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2878_ = v___x_2875_;
v_isShared_2879_ = v_isSharedCheck_2883_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_a_2876_);
lean_dec(v___x_2875_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2883_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___x_2881_; 
if (v_isShared_2879_ == 0)
{
v___x_2881_ = v___x_2878_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_a_2876_);
v___x_2881_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
return v___x_2881_;
}
}
}
}
v___jp_2884_:
{
if (lean_obj_tag(v___y_2886_) == 1)
{
lean_object* v_val_2892_; lean_object* v___x_2893_; 
v_val_2892_ = lean_ctor_get(v___y_2886_, 0);
lean_inc_n(v_val_2892_, 2);
v___x_2893_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_val_2892_, v___x_2624_, v___y_2890_, v___y_2891_);
if (lean_obj_tag(v___x_2893_) == 0)
{
lean_object* v___x_2894_; lean_object* v_env_2895_; lean_object* v___x_2896_; lean_object* v_a_2897_; lean_object* v___x_2898_; uint8_t v___x_2899_; 
lean_dec_ref_known(v___x_2893_, 1);
v___x_2894_ = lean_st_ref_get(v___y_2891_);
v_env_2895_ = lean_ctor_get(v___x_2894_, 0);
lean_inc_ref(v_env_2895_);
lean_dec(v___x_2894_);
v___x_2896_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_2890_, v___y_2891_);
v_a_2897_ = lean_ctor_get(v___x_2896_, 0);
lean_inc(v_a_2897_);
lean_dec_ref(v___x_2896_);
v___x_2898_ = l_Lean_Linter_linter_deprecated;
v___x_2899_ = l_Lean_Linter_getLinterValue(v___x_2898_, v_a_2897_);
lean_dec(v_a_2897_);
if (v___x_2899_ == 0)
{
lean_dec_ref(v___x_2626_);
v___y_2810_ = v_val_2892_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2886_;
v___y_2813_ = v___y_2887_;
v___y_2814_ = v_env_2895_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
v___y_2817_ = v___y_2890_;
v___y_2818_ = v___y_2891_;
goto v___jp_2809_;
}
else
{
lean_object* v___x_2900_; lean_object* v___x_2901_; uint8_t v___x_2902_; 
v___x_2900_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2890_);
v___x_2901_ = l_Lean_Linter_linter_deprecated_deprecatedTarget;
v___x_2902_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2900_, v___x_2901_);
lean_dec_ref(v___x_2900_);
if (v___x_2902_ == 0)
{
lean_dec_ref(v___x_2626_);
v___y_2810_ = v_val_2892_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2886_;
v___y_2813_ = v___y_2887_;
v___y_2814_ = v_env_2895_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
v___y_2817_ = v___y_2890_;
v___y_2818_ = v___y_2891_;
goto v___jp_2809_;
}
else
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2903_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2895_, v_val_2892_);
lean_inc(v_val_2892_);
v___x_2904_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v___x_2626_, v_a_2627_, v___x_2624_, v_env_2895_, v_val_2892_, v___x_2903_);
lean_dec(v___x_2903_);
if (lean_obj_tag(v___x_2904_) == 1)
{
lean_object* v_val_2905_; lean_object* v_name_2906_; lean_object* v_newName_x3f_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; 
v_val_2905_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_val_2905_);
lean_dec_ref_known(v___x_2904_, 1);
v_name_2906_ = lean_ctor_get(v___x_2901_, 0);
v_newName_x3f_2907_ = lean_ctor_get(v_val_2905_, 0);
lean_inc(v_newName_x3f_2907_);
lean_dec(v_val_2905_);
v___x_2908_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_name_2906_);
v___x_2909_ = l_Lean_MessageData_ofName(v_name_2906_);
v___x_2910_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2908_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
v___x_2911_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2912_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2910_);
lean_ctor_set(v___x_2912_, 1, v___x_2911_);
v___x_2913_ = l_Lean_MessageData_note(v___x_2912_);
if (lean_obj_tag(v_newName_x3f_2907_) == 0)
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2914_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2892_);
v___x_2915_ = l_Lean_MessageData_ofConstName(v_val_2892_, v___x_2759_);
v___x_2916_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2914_);
lean_ctor_set(v___x_2916_, 1, v___x_2915_);
v___x_2917_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2918_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2918_, 0, v___x_2916_);
lean_ctor_set(v___x_2918_, 1, v___x_2917_);
lean_inc(v_declName_2628_);
v___x_2919_ = l_Lean_MessageData_ofConstName(v_declName_2628_, v___x_2759_);
v___x_2920_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2920_, 0, v___x_2918_);
lean_ctor_set(v___x_2920_, 1, v___x_2919_);
v___x_2921_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2922_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2922_, 0, v___x_2920_);
lean_ctor_set(v___x_2922_, 1, v___x_2921_);
v___x_2923_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2922_);
lean_ctor_set(v___x_2923_, 1, v___x_2913_);
v___x_2924_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2923_, v___y_2890_, v___y_2891_);
if (lean_obj_tag(v___x_2924_) == 0)
{
lean_dec_ref_known(v___x_2924_, 1);
v___y_2810_ = v_val_2892_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2886_;
v___y_2813_ = v___y_2887_;
v___y_2814_ = v_env_2895_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
v___y_2817_ = v___y_2890_;
v___y_2818_ = v___y_2891_;
goto v___jp_2809_;
}
else
{
lean_object* v_a_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2932_; 
lean_dec_ref(v_env_2895_);
lean_dec_ref_known(v___y_2886_, 1);
lean_dec(v_val_2892_);
lean_dec(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec(v___y_2887_);
lean_dec(v___y_2885_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v_a_2925_ = lean_ctor_get(v___x_2924_, 0);
v_isSharedCheck_2932_ = !lean_is_exclusive(v___x_2924_);
if (v_isSharedCheck_2932_ == 0)
{
v___x_2927_ = v___x_2924_;
v_isShared_2928_ = v_isSharedCheck_2932_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_a_2925_);
lean_dec(v___x_2924_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2932_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v___x_2930_; 
if (v_isShared_2928_ == 0)
{
v___x_2930_ = v___x_2927_;
goto v_reusejp_2929_;
}
else
{
lean_object* v_reuseFailAlloc_2931_; 
v_reuseFailAlloc_2931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2931_, 0, v_a_2925_);
v___x_2930_ = v_reuseFailAlloc_2931_;
goto v_reusejp_2929_;
}
v_reusejp_2929_:
{
return v___x_2930_;
}
}
}
}
else
{
lean_object* v_val_2933_; uint8_t v___x_2934_; 
v_val_2933_ = lean_ctor_get(v_newName_x3f_2907_, 0);
lean_inc(v_val_2933_);
lean_dec_ref_known(v_newName_x3f_2907_, 1);
v___x_2934_ = lean_name_eq(v_val_2933_, v_val_2892_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2935_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2892_);
v___x_2936_ = l_Lean_MessageData_ofConstName(v_val_2892_, v___x_2759_);
v___x_2937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2937_, 0, v___x_2935_);
lean_ctor_set(v___x_2937_, 1, v___x_2936_);
v___x_2938_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2939_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2937_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
lean_inc(v_val_2933_);
v___x_2940_ = l_Lean_MessageData_ofConstName(v_val_2933_, v___x_2759_);
lean_inc_ref_n(v___x_2940_, 2);
v___x_2941_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set(v___x_2941_, 1, v___x_2940_);
v___x_2942_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2943_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2941_);
lean_ctor_set(v___x_2943_, 1, v___x_2942_);
lean_inc(v_declName_2628_);
v___x_2944_ = l_Lean_MessageData_ofConstName(v_declName_2628_, v___x_2759_);
v___x_2945_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2943_);
lean_ctor_set(v___x_2945_, 1, v___x_2944_);
v___x_2946_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2947_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2945_);
lean_ctor_set(v___x_2947_, 1, v___x_2946_);
v___x_2948_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2947_);
lean_ctor_set(v___x_2948_, 1, v___x_2940_);
v___x_2949_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2950_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2948_);
lean_ctor_set(v___x_2950_, 1, v___x_2949_);
v___x_2951_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
lean_ctor_set(v___x_2951_, 1, v___x_2913_);
if (lean_obj_tag(v___y_2888_) == 1)
{
lean_object* v_val_2952_; lean_object* v___x_2953_; 
v_val_2952_ = lean_ctor_get(v___y_2888_, 0);
v___x_2953_ = l_Lean_Syntax_getRange_x3f(v_val_2952_, v___x_2759_);
if (lean_obj_tag(v___x_2953_) == 0)
{
lean_dec_ref(v___x_2940_);
lean_dec(v_val_2933_);
v___y_2865_ = v_val_2892_;
v___y_2866_ = v___y_2885_;
v___y_2867_ = v___y_2886_;
v___y_2868_ = v_env_2895_;
v___y_2869_ = v___y_2887_;
v___y_2870_ = v___y_2888_;
v___y_2871_ = v___y_2889_;
v_msg_2872_ = v___x_2951_;
v___y_2873_ = v___y_2890_;
v___y_2874_ = v___y_2891_;
goto v___jp_2864_;
}
else
{
lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_3016_; 
v_isSharedCheck_3016_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_3016_ == 0)
{
lean_object* v_unused_3017_; 
v_unused_3017_ = lean_ctor_get(v___x_2953_, 0);
lean_dec(v_unused_3017_);
v___x_2955_ = v___x_2953_;
v_isShared_2956_ = v_isSharedCheck_3016_;
goto v_resetjp_2954_;
}
else
{
lean_dec(v___x_2953_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_3016_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
uint8_t v___x_2957_; uint8_t v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; uint64_t v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; 
v___x_2957_ = 1;
v___x_2958_ = 0;
v___x_2959_ = 2;
v___x_2960_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2960_, 0, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 1, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 2, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 3, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 4, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 5, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 6, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 7, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 8, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 9, v___x_2957_);
lean_ctor_set_uint8(v___x_2960_, 10, v___x_2958_);
lean_ctor_set_uint8(v___x_2960_, 11, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 12, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 13, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 14, v___x_2959_);
lean_ctor_set_uint8(v___x_2960_, 15, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 16, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 17, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 18, v___x_2902_);
lean_ctor_set_uint8(v___x_2960_, 19, v___x_2934_);
lean_ctor_set_uint8(v___x_2960_, 20, v___x_2902_);
v___x_2961_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2960_);
v___x_2962_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2962_, 0, v___x_2960_);
lean_ctor_set_uint64(v___x_2962_, sizeof(void*)*1, v___x_2961_);
v___x_2963_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2964_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2965_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2966_ = lean_box(0);
lean_inc_n(v___x_2625_, 2);
v___x_2967_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2967_, 0, v___x_2962_);
lean_ctor_set(v___x_2967_, 1, v___x_2625_);
lean_ctor_set(v___x_2967_, 2, v___x_2964_);
lean_ctor_set(v___x_2967_, 3, v___x_2965_);
lean_ctor_set(v___x_2967_, 4, v___x_2966_);
lean_ctor_set(v___x_2967_, 5, v___x_2762_);
lean_ctor_set(v___x_2967_, 6, v___x_2966_);
lean_ctor_set_uint8(v___x_2967_, sizeof(void*)*7, v___x_2624_);
lean_ctor_set_uint8(v___x_2967_, sizeof(void*)*7 + 1, v___x_2624_);
lean_ctor_set_uint8(v___x_2967_, sizeof(void*)*7 + 2, v___x_2624_);
lean_ctor_set_uint8(v___x_2967_, sizeof(void*)*7 + 3, v___x_2759_);
v___x_2968_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2969_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2970_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2971_, 0, v___x_2968_);
lean_ctor_set(v___x_2971_, 1, v___x_2969_);
lean_ctor_set(v___x_2971_, 2, v___x_2625_);
lean_ctor_set(v___x_2971_, 3, v___x_2963_);
lean_ctor_set(v___x_2971_, 4, v___x_2970_);
v___x_2972_ = lean_st_mk_ref(v___x_2971_);
v___x_2973_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_val_2933_, v___x_2624_, v___x_2967_, v___x_2972_, v___y_2890_, v___y_2891_);
lean_dec_ref_known(v___x_2967_, 7);
if (lean_obj_tag(v___x_2973_) == 0)
{
lean_object* v_a_2974_; lean_object* v___x_2975_; 
v_a_2974_ = lean_ctor_get(v___x_2973_, 0);
lean_inc(v_a_2974_);
lean_dec_ref_known(v___x_2973_, 1);
v___x_2975_ = lean_st_ref_get(v___x_2972_);
lean_dec(v___x_2972_);
lean_dec(v___x_2975_);
if (lean_obj_tag(v_a_2974_) == 1)
{
lean_object* v_val_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_3007_; 
v_val_2976_ = lean_ctor_get(v_a_2974_, 0);
v_isSharedCheck_3007_ = !lean_is_exclusive(v_a_2974_);
if (v_isSharedCheck_3007_ == 0)
{
v___x_2978_ = v_a_2974_;
v_isShared_2979_ = v_isSharedCheck_3007_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_val_2976_);
lean_dec(v_a_2974_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_3007_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2986_; 
v___x_2980_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2981_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2980_);
lean_ctor_set(v___x_2981_, 1, v___x_2940_);
v___x_2982_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2983_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2983_, 0, v___x_2981_);
lean_ctor_set(v___x_2983_, 1, v___x_2982_);
v___x_2984_ = l_Lean_Name_toString(v_val_2976_, v___x_2759_);
if (v_isShared_2956_ == 0)
{
lean_ctor_set(v___x_2955_, 0, v___x_2984_);
v___x_2986_ = v___x_2955_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v___x_2984_);
v___x_2986_ = v_reuseFailAlloc_3006_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
lean_object* v___x_2987_; uint8_t v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2993_; 
v___x_2987_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2987_, 0, v___x_2986_);
lean_ctor_set(v___x_2987_, 1, v___x_2966_);
lean_ctor_set(v___x_2987_, 2, v___x_2966_);
lean_ctor_set(v___x_2987_, 3, v___x_2966_);
lean_ctor_set(v___x_2987_, 4, v___x_2966_);
lean_ctor_set(v___x_2987_, 5, v___x_2966_);
v___x_2988_ = 0;
v___x_2989_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2989_, 0, v___x_2987_);
lean_ctor_set(v___x_2989_, 1, v___x_2966_);
lean_ctor_set(v___x_2989_, 2, v___x_2966_);
lean_ctor_set_uint8(v___x_2989_, sizeof(void*)*3, v___x_2988_);
v___x_2990_ = lean_mk_empty_array_with_capacity(v___x_2763_);
v___x_2991_ = lean_array_push(v___x_2990_, v___x_2989_);
lean_inc(v_val_2952_);
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 0, v_val_2952_);
v___x_2993_ = v___x_2978_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_3005_; 
v_reuseFailAlloc_3005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3005_, 0, v_val_2952_);
v___x_2993_ = v_reuseFailAlloc_3005_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
lean_object* v___x_2994_; 
v___x_2994_ = l_Lean_MessageData_hint(v___x_2983_, v___x_2991_, v___x_2993_, v___x_2966_, v___x_2624_, v___y_2890_, v___y_2891_);
lean_dec_ref(v___x_2991_);
if (lean_obj_tag(v___x_2994_) == 0)
{
lean_object* v_a_2995_; lean_object* v___x_2996_; 
v_a_2995_ = lean_ctor_get(v___x_2994_, 0);
lean_inc(v_a_2995_);
lean_dec_ref_known(v___x_2994_, 1);
v___x_2996_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2996_, 0, v___x_2951_);
lean_ctor_set(v___x_2996_, 1, v_a_2995_);
v___y_2865_ = v_val_2892_;
v___y_2866_ = v___y_2885_;
v___y_2867_ = v___y_2886_;
v___y_2868_ = v_env_2895_;
v___y_2869_ = v___y_2887_;
v___y_2870_ = v___y_2888_;
v___y_2871_ = v___y_2889_;
v_msg_2872_ = v___x_2996_;
v___y_2873_ = v___y_2890_;
v___y_2874_ = v___y_2891_;
goto v___jp_2864_;
}
else
{
lean_object* v_a_2997_; lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3004_; 
lean_dec_ref_known(v___y_2888_, 1);
lean_dec_ref_known(v___x_2951_, 2);
lean_dec_ref(v_env_2895_);
lean_dec(v_val_2892_);
lean_dec_ref_known(v___y_2886_, 1);
lean_dec(v___y_2889_);
lean_dec(v___y_2887_);
lean_dec(v___y_2885_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v_a_2997_ = lean_ctor_get(v___x_2994_, 0);
v_isSharedCheck_3004_ = !lean_is_exclusive(v___x_2994_);
if (v_isSharedCheck_3004_ == 0)
{
v___x_2999_ = v___x_2994_;
v_isShared_3000_ = v_isSharedCheck_3004_;
goto v_resetjp_2998_;
}
else
{
lean_inc(v_a_2997_);
lean_dec(v___x_2994_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3004_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
lean_object* v___x_3002_; 
if (v_isShared_3000_ == 0)
{
v___x_3002_ = v___x_2999_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v_a_2997_);
v___x_3002_ = v_reuseFailAlloc_3003_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
return v___x_3002_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_2974_);
lean_del_object(v___x_2955_);
lean_dec_ref(v___x_2940_);
v___y_2865_ = v_val_2892_;
v___y_2866_ = v___y_2885_;
v___y_2867_ = v___y_2886_;
v___y_2868_ = v_env_2895_;
v___y_2869_ = v___y_2887_;
v___y_2870_ = v___y_2888_;
v___y_2871_ = v___y_2889_;
v_msg_2872_ = v___x_2951_;
v___y_2873_ = v___y_2890_;
v___y_2874_ = v___y_2891_;
goto v___jp_2864_;
}
}
else
{
lean_object* v_a_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3015_; 
lean_dec(v___x_2972_);
lean_del_object(v___x_2955_);
lean_dec_ref_known(v___y_2888_, 1);
lean_dec_ref_known(v___x_2951_, 2);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v_env_2895_);
lean_dec_ref_known(v___y_2886_, 1);
lean_dec(v_val_2892_);
lean_dec(v___y_2889_);
lean_dec(v___y_2887_);
lean_dec(v___y_2885_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v_a_3008_ = lean_ctor_get(v___x_2973_, 0);
v_isSharedCheck_3015_ = !lean_is_exclusive(v___x_2973_);
if (v_isSharedCheck_3015_ == 0)
{
v___x_3010_ = v___x_2973_;
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_a_3008_);
lean_dec(v___x_2973_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3013_; 
if (v_isShared_3011_ == 0)
{
v___x_3013_ = v___x_3010_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v_a_3008_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
return v___x_3013_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_2940_);
lean_dec(v_val_2933_);
v___y_2865_ = v_val_2892_;
v___y_2866_ = v___y_2885_;
v___y_2867_ = v___y_2886_;
v___y_2868_ = v_env_2895_;
v___y_2869_ = v___y_2887_;
v___y_2870_ = v___y_2888_;
v___y_2871_ = v___y_2889_;
v_msg_2872_ = v___x_2951_;
v___y_2873_ = v___y_2890_;
v___y_2874_ = v___y_2891_;
goto v___jp_2864_;
}
}
else
{
lean_dec(v_val_2933_);
lean_dec_ref(v___x_2913_);
v___y_2810_ = v_val_2892_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2886_;
v___y_2813_ = v___y_2887_;
v___y_2814_ = v_env_2895_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
v___y_2817_ = v___y_2890_;
v___y_2818_ = v___y_2891_;
goto v___jp_2809_;
}
}
}
else
{
lean_dec(v___x_2904_);
v___y_2810_ = v_val_2892_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2886_;
v___y_2813_ = v___y_2887_;
v___y_2814_ = v_env_2895_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
v___y_2817_ = v___y_2890_;
v___y_2818_ = v___y_2891_;
goto v___jp_2809_;
}
}
}
}
else
{
lean_object* v_a_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3025_; 
lean_dec_ref_known(v___y_2886_, 1);
lean_dec(v_val_2892_);
lean_dec(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec(v___y_2887_);
lean_dec(v___y_2885_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v_a_3018_ = lean_ctor_get(v___x_2893_, 0);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_2893_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3020_ = v___x_2893_;
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_a_3018_);
lean_dec(v___x_2893_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3023_; 
if (v_isShared_3021_ == 0)
{
v___x_3023_ = v___x_3020_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_a_3018_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
}
}
else
{
lean_dec(v___y_2889_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___y_2701_ = v___y_2885_;
v___y_2702_ = v___y_2886_;
v___y_2703_ = v___y_2887_;
v___y_2704_ = v___y_2888_;
v___y_2705_ = v___y_2890_;
v___y_2706_ = v___y_2891_;
goto v___jp_2700_;
}
}
v___jp_3026_:
{
lean_object* v___x_3034_; uint8_t v___x_3035_; 
lean_inc(v_declName_2628_);
v___x_3034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3034_, 0, v_declName_2628_);
v___x_3035_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(v_a_3033_, v___x_3034_);
lean_dec_ref_known(v___x_3034_, 1);
if (v___x_3035_ == 0)
{
v___y_2885_ = v___y_3028_;
v___y_2886_ = v_a_3033_;
v___y_2887_ = v___y_3029_;
v___y_2888_ = v___y_3031_;
v___y_2889_ = v___y_3032_;
v___y_2890_ = v___y_3027_;
v___y_2891_ = v___y_3030_;
goto v___jp_2884_;
}
else
{
lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v_a_3042_; lean_object* v___x_3044_; uint8_t v_isShared_3045_; uint8_t v_isSharedCheck_3049_; 
lean_dec(v_a_3033_);
lean_dec(v___y_3032_);
lean_dec(v___y_3031_);
lean_dec(v___y_3029_);
lean_dec(v___y_3028_);
lean_dec(v_stx_2629_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___x_3036_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3037_ = l_Lean_MessageData_ofConstName(v_declName_2628_, v___x_2759_);
v___x_3038_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3036_);
lean_ctor_set(v___x_3038_, 1, v___x_3037_);
v___x_3039_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3040_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3038_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
v___x_3041_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3040_, v___y_3027_, v___y_3030_);
v_a_3042_ = lean_ctor_get(v___x_3041_, 0);
v_isSharedCheck_3049_ = !lean_is_exclusive(v___x_3041_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3044_ = v___x_3041_;
v_isShared_3045_ = v_isSharedCheck_3049_;
goto v_resetjp_3043_;
}
else
{
lean_inc(v_a_3042_);
lean_dec(v___x_3041_);
v___x_3044_ = lean_box(0);
v_isShared_3045_ = v_isSharedCheck_3049_;
goto v_resetjp_3043_;
}
v_resetjp_3043_:
{
lean_object* v___x_3047_; 
if (v_isShared_3045_ == 0)
{
v___x_3047_ = v___x_3044_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v_a_3042_);
v___x_3047_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
return v___x_3047_;
}
}
}
}
v___jp_3050_:
{
if (lean_obj_tag(v___y_3052_) == 0)
{
lean_object* v___x_3057_; 
v___x_3057_ = lean_box(0);
v___y_3027_ = v___y_3055_;
v___y_3028_ = v_since_x3f_3054_;
v___y_3029_ = v___y_3051_;
v___y_3030_ = v___y_3056_;
v___y_3031_ = v___y_3052_;
v___y_3032_ = v___y_3053_;
v_a_3033_ = v___x_3057_;
goto v___jp_3026_;
}
else
{
lean_object* v_val_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v_val_3058_ = lean_ctor_get(v___y_3052_, 0);
v___x_3059_ = lean_box(0);
lean_inc(v_val_3058_);
v___x_3060_ = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_val_3058_, v___x_3059_, v___y_3055_, v___y_3056_);
if (lean_obj_tag(v___x_3060_) == 0)
{
lean_object* v_a_3061_; lean_object* v___x_3062_; 
v_a_3061_ = lean_ctor_get(v___x_3060_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___x_3060_, 1);
v___x_3062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3062_, 0, v_a_3061_);
v___y_3027_ = v___y_3055_;
v___y_3028_ = v_since_x3f_3054_;
v___y_3029_ = v___y_3051_;
v___y_3030_ = v___y_3056_;
v___y_3031_ = v___y_3052_;
v___y_3032_ = v___y_3053_;
v_a_3033_ = v___x_3062_;
goto v___jp_3026_;
}
else
{
lean_object* v_a_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3070_; 
lean_dec_ref_known(v___y_3052_, 1);
lean_dec(v_since_x3f_3054_);
lean_dec(v___y_3053_);
lean_dec(v___y_3051_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v_a_3063_ = lean_ctor_get(v___x_3060_, 0);
v_isSharedCheck_3070_ = !lean_is_exclusive(v___x_3060_);
if (v_isSharedCheck_3070_ == 0)
{
v___x_3065_ = v___x_3060_;
v_isShared_3066_ = v_isSharedCheck_3070_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_a_3063_);
lean_dec(v___x_3060_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3070_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3068_; 
if (v_isShared_3066_ == 0)
{
v___x_3068_ = v___x_3065_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_a_3063_);
v___x_3068_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
return v___x_3068_;
}
}
}
}
}
v___jp_3071_:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; 
v___x_3078_ = lean_unsigned_to_nat(4u);
v___x_3079_ = l_Lean_Syntax_getArg(v_stx_2629_, v___x_3078_);
v___x_3080_ = l_Lean_Syntax_isNone(v___x_3079_);
if (v___x_3080_ == 0)
{
lean_object* v___x_3081_; uint8_t v___x_3082_; 
v___x_3081_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3079_);
v___x_3082_ = l_Lean_Syntax_matchesNull(v___x_3079_, v___x_3081_);
if (v___x_3082_ == 0)
{
lean_object* v___x_3083_; lean_object* v___x_3084_; 
lean_dec(v___x_3079_);
lean_dec(v_typeChanged_x3f_3075_);
lean_dec(v___y_3074_);
lean_dec(v___y_3073_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___x_3083_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3084_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3083_, v___y_3076_, v___y_3077_);
return v___x_3084_;
}
else
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3085_ = l_Lean_Syntax_getArg(v___x_3079_, v___y_3072_);
lean_dec(v___x_3079_);
v___x_3086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3086_, 0, v___x_3085_);
v___y_3051_ = v___y_3073_;
v___y_3052_ = v___y_3074_;
v___y_3053_ = v_typeChanged_x3f_3075_;
v_since_x3f_3054_ = v___x_3086_;
v___y_3055_ = v___y_3076_;
v___y_3056_ = v___y_3077_;
goto v___jp_3050_;
}
}
else
{
lean_object* v___x_3087_; 
lean_dec(v___x_3079_);
v___x_3087_ = lean_box(0);
v___y_3051_ = v___y_3073_;
v___y_3052_ = v___y_3074_;
v___y_3053_ = v_typeChanged_x3f_3075_;
v_since_x3f_3054_ = v___x_3087_;
v___y_3055_ = v___y_3076_;
v___y_3056_ = v___y_3077_;
goto v___jp_3050_;
}
}
v___jp_3088_:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; uint8_t v___x_3095_; 
v___x_3093_ = lean_unsigned_to_nat(3u);
v___x_3094_ = l_Lean_Syntax_getArg(v_stx_2629_, v___x_3093_);
v___x_3095_ = l_Lean_Syntax_isNone(v___x_3094_);
if (v___x_3095_ == 0)
{
uint8_t v___x_3096_; 
lean_inc(v___x_3094_);
v___x_3096_ = l_Lean_Syntax_matchesNull(v___x_3094_, v___x_2763_);
if (v___x_3096_ == 0)
{
lean_object* v___x_3097_; lean_object* v___x_3098_; 
lean_dec(v___x_3094_);
lean_dec(v_text_x3f_3090_);
lean_dec(v___y_3089_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___x_3097_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3098_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3097_, v___y_3091_, v___y_3092_);
return v___x_3098_;
}
else
{
lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3099_ = l_Lean_Syntax_getArg(v___x_3094_, v___x_2762_);
lean_dec(v___x_3094_);
v___x_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3100_, 0, v___x_3099_);
v___y_3072_ = v___x_3093_;
v___y_3073_ = v_text_x3f_3090_;
v___y_3074_ = v___y_3089_;
v_typeChanged_x3f_3075_ = v___x_3100_;
v___y_3076_ = v___y_3091_;
v___y_3077_ = v___y_3092_;
goto v___jp_3071_;
}
}
else
{
lean_object* v___x_3101_; 
lean_dec(v___x_3094_);
v___x_3101_ = lean_box(0);
v___y_3072_ = v___x_3093_;
v___y_3073_ = v_text_x3f_3090_;
v___y_3074_ = v___y_3089_;
v_typeChanged_x3f_3075_ = v___x_3101_;
v___y_3076_ = v___y_3091_;
v___y_3077_ = v___y_3092_;
goto v___jp_3071_;
}
}
v___jp_3102_:
{
lean_object* v___x_3106_; lean_object* v___x_3107_; uint8_t v___x_3108_; 
v___x_3106_ = lean_unsigned_to_nat(2u);
v___x_3107_ = l_Lean_Syntax_getArg(v_stx_2629_, v___x_3106_);
v___x_3108_ = l_Lean_Syntax_isNone(v___x_3107_);
if (v___x_3108_ == 0)
{
uint8_t v___x_3109_; 
lean_inc(v___x_3107_);
v___x_3109_ = l_Lean_Syntax_matchesNull(v___x_3107_, v___x_2763_);
if (v___x_3109_ == 0)
{
lean_object* v___x_3110_; lean_object* v___x_3111_; 
lean_dec(v___x_3107_);
lean_dec(v_id_x3f_3103_);
lean_dec(v_stx_2629_);
lean_dec(v_declName_2628_);
lean_dec_ref(v___x_2626_);
lean_dec(v___x_2625_);
lean_dec_ref(v___f_2623_);
v___x_3110_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3111_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3110_, v___y_3104_, v___y_3105_);
return v___x_3111_;
}
else
{
lean_object* v___x_3112_; lean_object* v___x_3113_; 
v___x_3112_ = l_Lean_Syntax_getArg(v___x_3107_, v___x_2762_);
lean_dec(v___x_3107_);
v___x_3113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3113_, 0, v___x_3112_);
v___y_3089_ = v_id_x3f_3103_;
v_text_x3f_3090_ = v___x_3113_;
v___y_3091_ = v___y_3104_;
v___y_3092_ = v___y_3105_;
goto v___jp_3088_;
}
}
else
{
lean_object* v___x_3114_; 
lean_dec(v___x_3107_);
v___x_3114_ = lean_box(0);
v___y_3089_ = v_id_x3f_3103_;
v_text_x3f_3090_ = v___x_3114_;
v___y_3091_ = v___y_3104_;
v___y_3092_ = v___y_3105_;
goto v___jp_3088_;
}
}
}
v___jp_2633_:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2637_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2637_, 0, v___y_2635_);
lean_ctor_set(v___x_2637_, 1, v___y_2634_);
lean_ctor_set(v___x_2637_, 2, v___y_2636_);
v___x_2638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2637_);
return v___x_2638_;
}
v___jp_2639_:
{
if (lean_obj_tag(v___y_2642_) == 0)
{
lean_object* v___x_2645_; 
v___x_2645_ = l_Lean_Linter_mkSinceHint(v_stx_2629_, v___y_2643_, v___y_2644_);
if (lean_obj_tag(v___x_2645_) == 0)
{
lean_object* v_a_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; 
v_a_2646_ = lean_ctor_get(v___x_2645_, 0);
lean_inc(v_a_2646_);
lean_dec_ref_known(v___x_2645_, 1);
v___x_2647_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2648_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2647_);
lean_ctor_set(v___x_2648_, 1, v_a_2646_);
v___x_2649_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2648_, v___y_2643_, v___y_2644_);
if (lean_obj_tag(v___x_2649_) == 0)
{
lean_dec_ref_known(v___x_2649_, 1);
v___y_2634_ = v___y_2640_;
v___y_2635_ = v___y_2641_;
v___y_2636_ = v___y_2642_;
goto v___jp_2633_;
}
else
{
lean_object* v_a_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2657_; 
lean_dec(v___y_2641_);
lean_dec(v___y_2640_);
v_a_2650_ = lean_ctor_get(v___x_2649_, 0);
v_isSharedCheck_2657_ = !lean_is_exclusive(v___x_2649_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2652_ = v___x_2649_;
v_isShared_2653_ = v_isSharedCheck_2657_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_a_2650_);
lean_dec(v___x_2649_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2657_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v___x_2655_; 
if (v_isShared_2653_ == 0)
{
v___x_2655_ = v___x_2652_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v_a_2650_);
v___x_2655_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
return v___x_2655_;
}
}
}
}
else
{
lean_object* v_a_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2665_; 
lean_dec(v___y_2641_);
lean_dec(v___y_2640_);
v_a_2658_ = lean_ctor_get(v___x_2645_, 0);
v_isSharedCheck_2665_ = !lean_is_exclusive(v___x_2645_);
if (v_isSharedCheck_2665_ == 0)
{
v___x_2660_ = v___x_2645_;
v_isShared_2661_ = v_isSharedCheck_2665_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_a_2658_);
lean_dec(v___x_2645_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2665_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2663_; 
if (v_isShared_2661_ == 0)
{
v___x_2663_ = v___x_2660_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v_a_2658_);
v___x_2663_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
return v___x_2663_;
}
}
}
}
else
{
lean_dec(v_stx_2629_);
v___y_2634_ = v___y_2640_;
v___y_2635_ = v___y_2641_;
v___y_2636_ = v___y_2642_;
goto v___jp_2633_;
}
}
v___jp_2666_:
{
if (lean_obj_tag(v___y_2671_) == 0)
{
if (lean_obj_tag(v___y_2667_) == 0)
{
lean_object* v___x_2673_; lean_object* v___x_2674_; 
v___x_2673_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2674_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2673_, v___y_2670_, v___y_2668_);
if (lean_obj_tag(v___x_2674_) == 0)
{
lean_dec_ref_known(v___x_2674_, 1);
v___y_2640_ = v___y_2667_;
v___y_2641_ = v___y_2669_;
v___y_2642_ = v___y_2672_;
v___y_2643_ = v___y_2670_;
v___y_2644_ = v___y_2668_;
goto v___jp_2639_;
}
else
{
lean_object* v_a_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2682_; 
lean_dec(v___y_2672_);
lean_dec(v___y_2669_);
lean_dec(v_stx_2629_);
v_a_2675_ = lean_ctor_get(v___x_2674_, 0);
v_isSharedCheck_2682_ = !lean_is_exclusive(v___x_2674_);
if (v_isSharedCheck_2682_ == 0)
{
v___x_2677_ = v___x_2674_;
v_isShared_2678_ = v_isSharedCheck_2682_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_a_2675_);
lean_dec(v___x_2674_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2682_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2680_; 
if (v_isShared_2678_ == 0)
{
v___x_2680_ = v___x_2677_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v_a_2675_);
v___x_2680_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
return v___x_2680_;
}
}
}
}
else
{
v___y_2640_ = v___y_2667_;
v___y_2641_ = v___y_2669_;
v___y_2642_ = v___y_2672_;
v___y_2643_ = v___y_2670_;
v___y_2644_ = v___y_2668_;
goto v___jp_2639_;
}
}
else
{
lean_dec_ref_known(v___y_2671_, 1);
v___y_2640_ = v___y_2667_;
v___y_2641_ = v___y_2669_;
v___y_2642_ = v___y_2672_;
v___y_2643_ = v___y_2670_;
v___y_2644_ = v___y_2668_;
goto v___jp_2639_;
}
}
v___jp_2683_:
{
if (lean_obj_tag(v___y_2684_) == 0)
{
lean_object* v___x_2690_; 
v___x_2690_ = lean_box(0);
v___y_2667_ = v___y_2689_;
v___y_2668_ = v___y_2685_;
v___y_2669_ = v___y_2686_;
v___y_2670_ = v___y_2688_;
v___y_2671_ = v___y_2687_;
v___y_2672_ = v___x_2690_;
goto v___jp_2666_;
}
else
{
lean_object* v_val_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2699_; 
v_val_2691_ = lean_ctor_get(v___y_2684_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___y_2684_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2693_ = v___y_2684_;
v_isShared_2694_ = v_isSharedCheck_2699_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_val_2691_);
lean_dec(v___y_2684_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2699_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v___x_2695_; lean_object* v___x_2697_; 
v___x_2695_ = l_Lean_TSyntax_getString(v_val_2691_);
lean_dec(v_val_2691_);
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 0, v___x_2695_);
v___x_2697_ = v___x_2693_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v___x_2695_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
v___y_2667_ = v___y_2689_;
v___y_2668_ = v___y_2685_;
v___y_2669_ = v___y_2686_;
v___y_2670_ = v___y_2688_;
v___y_2671_ = v___y_2687_;
v___y_2672_ = v___x_2697_;
goto v___jp_2666_;
}
}
}
}
v___jp_2700_:
{
if (lean_obj_tag(v___y_2703_) == 0)
{
lean_object* v___x_2707_; 
v___x_2707_ = lean_box(0);
v___y_2684_ = v___y_2701_;
v___y_2685_ = v___y_2706_;
v___y_2686_ = v___y_2702_;
v___y_2687_ = v___y_2704_;
v___y_2688_ = v___y_2705_;
v___y_2689_ = v___x_2707_;
goto v___jp_2683_;
}
else
{
lean_object* v_val_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2716_; 
v_val_2708_ = lean_ctor_get(v___y_2703_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___y_2703_);
if (v_isSharedCheck_2716_ == 0)
{
v___x_2710_ = v___y_2703_;
v_isShared_2711_ = v_isSharedCheck_2716_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_val_2708_);
lean_dec(v___y_2703_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2716_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___x_2712_; lean_object* v___x_2714_; 
v___x_2712_ = l_Lean_TSyntax_getString(v_val_2708_);
lean_dec(v_val_2708_);
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 0, v___x_2712_);
v___x_2714_ = v___x_2710_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v___x_2712_);
v___x_2714_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
v___y_2684_ = v___y_2701_;
v___y_2685_ = v___y_2706_;
v___y_2686_ = v___y_2702_;
v___y_2687_ = v___y_2704_;
v___y_2688_ = v___y_2705_;
v___y_2689_ = v___x_2714_;
goto v___jp_2683_;
}
}
}
}
v___jp_2717_:
{
lean_object* v_type_2727_; lean_object* v_type_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v_type_2727_ = lean_ctor_get(v___y_2719_, 2);
lean_inc_ref(v_type_2727_);
lean_dec_ref(v___y_2719_);
v_type_2728_ = lean_ctor_get(v___y_2721_, 2);
lean_inc_ref(v_type_2728_);
lean_dec_ref(v___y_2721_);
v___x_2729_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2730_ = l_Lean_indentExpr(v_type_2727_);
v___x_2731_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2731_, 0, v___x_2729_);
lean_ctor_set(v___x_2731_, 1, v___x_2730_);
v___x_2732_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2733_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2731_);
lean_ctor_set(v___x_2733_, 1, v___x_2732_);
v___x_2734_ = l_Lean_indentExpr(v_type_2728_);
v___x_2735_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2733_);
lean_ctor_set(v___x_2735_, 1, v___x_2734_);
v___x_2736_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2737_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2737_, 0, v___x_2735_);
lean_ctor_set(v___x_2737_, 1, v___x_2736_);
v___x_2738_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2738_, 0, v___x_2737_);
lean_ctor_set(v___x_2738_, 1, v_hint_2724_);
v___x_2739_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2738_, v___y_2725_, v___y_2726_);
if (lean_obj_tag(v___x_2739_) == 0)
{
lean_dec_ref_known(v___x_2739_, 1);
v___y_2701_ = v___y_2718_;
v___y_2702_ = v___y_2720_;
v___y_2703_ = v___y_2722_;
v___y_2704_ = v___y_2723_;
v___y_2705_ = v___y_2725_;
v___y_2706_ = v___y_2726_;
goto v___jp_2700_;
}
else
{
lean_object* v_a_2740_; lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2747_; 
lean_dec(v___y_2723_);
lean_dec(v___y_2722_);
lean_dec(v___y_2720_);
lean_dec(v___y_2718_);
lean_dec(v_stx_2629_);
v_a_2740_ = lean_ctor_get(v___x_2739_, 0);
v_isSharedCheck_2747_ = !lean_is_exclusive(v___x_2739_);
if (v_isSharedCheck_2747_ == 0)
{
v___x_2742_ = v___x_2739_;
v_isShared_2743_ = v_isSharedCheck_2747_;
goto v_resetjp_2741_;
}
else
{
lean_inc(v_a_2740_);
lean_dec(v___x_2739_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2747_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
lean_object* v___x_2745_; 
if (v_isShared_2743_ == 0)
{
v___x_2745_ = v___x_2742_;
goto v_reusejp_2744_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v_a_2740_);
v___x_2745_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2744_;
}
v_reusejp_2744_:
{
return v___x_2745_;
}
}
}
}
v___jp_2748_:
{
lean_object* v___x_2757_; 
v___x_2757_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___y_2718_ = v___y_2749_;
v___y_2719_ = v___y_2751_;
v___y_2720_ = v___y_2752_;
v___y_2721_ = v___y_2753_;
v___y_2722_ = v___y_2754_;
v___y_2723_ = v___y_2756_;
v_hint_2724_ = v___x_2757_;
v___y_2725_ = v___y_2755_;
v___y_2726_ = v___y_2750_;
goto v___jp_2717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v___x_3123_, lean_object* v___x_3124_, lean_object* v___f_3125_, lean_object* v___x_3126_, lean_object* v___x_3127_, lean_object* v___x_3128_, lean_object* v_a_3129_, lean_object* v_declName_3130_, lean_object* v_stx_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_){
_start:
{
uint8_t v___x_48650__boxed_3135_; lean_object* v_res_3136_; 
v___x_48650__boxed_3135_ = lean_unbox(v___x_3126_);
v_res_3136_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v___x_3123_, v___x_3124_, v___f_3125_, v___x_48650__boxed_3135_, v___x_3127_, v___x_3128_, v_a_3129_, v_declName_3130_, v_stx_3131_, v___y_3132_, v___y_3133_);
lean_dec(v___y_3133_);
lean_dec_ref(v___y_3132_);
lean_dec_ref(v_a_3129_);
return v_res_3136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_3154_; lean_object* v___f_3155_; lean_object* v___f_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; uint8_t v___x_3161_; lean_object* v___x_3162_; 
v___f_3154_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3155_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3156_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3157_ = lean_box(1);
v___x_3158_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3159_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3160_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3161_ = 0;
v___x_3162_ = l_Lean_registerParametricAttributeExt___redArg(v___x_3160_, v___x_3161_, v___f_3154_, v___x_3161_);
if (lean_obj_tag(v___x_3162_) == 0)
{
lean_object* v_a_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___f_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; 
v_a_3163_ = lean_ctor_get(v___x_3162_, 0);
lean_inc_n(v_a_3163_, 2);
lean_dec_ref_known(v___x_3162_, 1);
v___x_3164_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3165_ = lean_box(v___x_3161_);
v___f_3166_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed), 12, 7);
lean_closure_set(v___f_3166_, 0, v___x_3159_);
lean_closure_set(v___f_3166_, 1, v___x_3164_);
lean_closure_set(v___f_3166_, 2, v___f_3155_);
lean_closure_set(v___f_3166_, 3, v___x_3165_);
lean_closure_set(v___f_3166_, 4, v___x_3157_);
lean_closure_set(v___f_3166_, 5, v___x_3158_);
lean_closure_set(v___f_3166_, 6, v_a_3163_);
v___x_3167_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3168_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3168_, 0, v___x_3167_);
lean_ctor_set(v___x_3168_, 1, v___f_3166_);
lean_ctor_set(v___x_3168_, 2, v___f_3156_);
lean_ctor_set(v___x_3168_, 3, v___f_3154_);
lean_ctor_set_uint8(v___x_3168_, sizeof(void*)*4, v___x_3161_);
v___x_3169_ = l_Lean_registerParametricAttributeForExt___redArg(v___x_3168_, v_a_3163_);
return v___x_3169_;
}
else
{
lean_object* v_a_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3177_; 
v_a_3170_ = lean_ctor_get(v___x_3162_, 0);
v_isSharedCheck_3177_ = !lean_is_exclusive(v___x_3162_);
if (v_isSharedCheck_3177_ == 0)
{
v___x_3172_ = v___x_3162_;
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_a_3170_);
lean_dec(v___x_3162_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v___x_3175_; 
if (v_isShared_3173_ == 0)
{
v___x_3175_ = v___x_3172_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v_a_3170_);
v___x_3175_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
return v___x_3175_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_a_3178_){
_start:
{
lean_object* v_res_3179_; 
v_res_3179_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
return v_res_3179_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_3180_, lean_object* v_msg_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_){
_start:
{
lean_object* v___x_3185_; 
v___x_3185_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_3181_, v___y_3182_, v___y_3183_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_3186_, lean_object* v_msg_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_){
_start:
{
lean_object* v_res_3191_; 
v_res_3191_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(v_00_u03b1_3186_, v_msg_3187_, v___y_3188_, v___y_3189_);
lean_dec(v___y_3189_);
lean_dec_ref(v___y_3188_);
return v_res_3191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object* v_00_u03b2_3192_){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg(){
_start:
{
lean_object* v___x_3195_; 
v___x_3195_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v___dummy_3196_){
_start:
{
lean_object* v_res_3197_; 
v_res_3197_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
return v_res_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_3198_){
_start:
{
lean_object* v___x_3199_; 
v___x_3199_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(lean_object* v_o_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_){
_start:
{
lean_object* v___x_3204_; 
v___x_3204_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_3200_, v___y_3202_);
return v___x_3204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___boxed(lean_object* v_o_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(v_o_3205_, v___y_3206_, v___y_3207_);
lean_dec(v___y_3207_);
lean_dec_ref(v___y_3206_);
return v_res_3209_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object* v_00_u03b2_3210_, lean_object* v_m_3211_, lean_object* v_a_3212_){
_start:
{
lean_object* v___x_3213_; 
v___x_3213_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_3211_, v_a_3212_);
return v___x_3213_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object* v_00_u03b2_3214_, lean_object* v_m_3215_, lean_object* v_a_3216_){
_start:
{
lean_object* v_res_3217_; 
v_res_3217_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(v_00_u03b2_3214_, v_m_3215_, v_a_3216_);
lean_dec(v_a_3216_);
lean_dec_ref(v_m_3215_);
return v_res_3217_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object* v_00_u03b2_3218_, lean_object* v_x_3219_, lean_object* v_x_3220_){
_start:
{
uint8_t v___x_3221_; 
v___x_3221_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_3219_, v_x_3220_);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object* v_00_u03b2_3222_, lean_object* v_x_3223_, lean_object* v_x_3224_){
_start:
{
uint8_t v_res_3225_; lean_object* v_r_3226_; 
v_res_3225_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(v_00_u03b2_3222_, v_x_3223_, v_x_3224_);
lean_dec_ref(v_x_3224_);
lean_dec_ref(v_x_3223_);
v_r_3226_ = lean_box(v_res_3225_);
return v_r_3226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(lean_object* v_00_u03b2_3227_, lean_object* v_a_3228_, lean_object* v_x_3229_){
_start:
{
lean_object* v___x_3230_; 
v___x_3230_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_3228_, v_x_3229_);
return v___x_3230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___boxed(lean_object* v_00_u03b2_3231_, lean_object* v_a_3232_, lean_object* v_x_3233_){
_start:
{
lean_object* v_res_3234_; 
v_res_3234_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(v_00_u03b2_3231_, v_a_3232_, v_x_3233_);
lean_dec(v_x_3233_);
lean_dec(v_a_3232_);
return v_res_3234_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(lean_object* v_00_u03b2_3235_, lean_object* v_x_3236_, size_t v_x_3237_, lean_object* v_x_3238_){
_start:
{
uint8_t v___x_3239_; 
v___x_3239_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_3236_, v_x_3237_, v_x_3238_);
return v___x_3239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___boxed(lean_object* v_00_u03b2_3240_, lean_object* v_x_3241_, lean_object* v_x_3242_, lean_object* v_x_3243_){
_start:
{
size_t v_x_49913__boxed_3244_; uint8_t v_res_3245_; lean_object* v_r_3246_; 
v_x_49913__boxed_3244_ = lean_unbox_usize(v_x_3242_);
lean_dec(v_x_3242_);
v_res_3245_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(v_00_u03b2_3240_, v_x_3241_, v_x_49913__boxed_3244_, v_x_3243_);
lean_dec_ref(v_x_3243_);
lean_dec_ref(v_x_3241_);
v_r_3246_ = lean_box(v_res_3245_);
return v_r_3246_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(lean_object* v_00_u03b4_3247_, lean_object* v_t_3248_, lean_object* v_k_3249_){
_start:
{
lean_object* v___x_3250_; 
v___x_3250_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_t_3248_, v_k_3249_);
return v___x_3250_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___boxed(lean_object* v_00_u03b4_3251_, lean_object* v_t_3252_, lean_object* v_k_3253_){
_start:
{
lean_object* v_res_3254_; 
v_res_3254_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(v_00_u03b4_3251_, v_t_3252_, v_k_3253_);
lean_dec(v_k_3253_);
lean_dec(v_t_3252_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(lean_object* v_n_u2080_3255_, lean_object* v_filter_3256_, lean_object* v_view_x3f_3257_, lean_object* v_inst_3258_, lean_object* v_R_3259_, lean_object* v_a_3260_, lean_object* v_b_3261_, lean_object* v_c_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_){
_start:
{
lean_object* v___x_3268_; 
v___x_3268_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_3255_, v_filter_3256_, v_view_x3f_3257_, v_a_3260_, v_b_3261_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_);
return v___x_3268_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___boxed(lean_object* v_n_u2080_3269_, lean_object* v_filter_3270_, lean_object* v_view_x3f_3271_, lean_object* v_inst_3272_, lean_object* v_R_3273_, lean_object* v_a_3274_, lean_object* v_b_3275_, lean_object* v_c_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_){
_start:
{
lean_object* v_res_3282_; 
v_res_3282_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(v_n_u2080_3269_, v_filter_3270_, v_view_x3f_3271_, v_inst_3272_, v_R_3273_, v_a_3274_, v_b_3275_, v_c_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_);
lean_dec(v___y_3280_);
lean_dec_ref(v___y_3279_);
lean_dec(v___y_3278_);
lean_dec_ref(v___y_3277_);
lean_dec(v_n_u2080_3269_);
return v_res_3282_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object* v_00_u03b2_3283_, lean_object* v_keys_3284_, lean_object* v_vals_3285_, lean_object* v_heq_3286_, lean_object* v_i_3287_, lean_object* v_k_3288_){
_start:
{
uint8_t v___x_3289_; 
v___x_3289_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_3284_, v_i_3287_, v_k_3288_);
return v___x_3289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object* v_00_u03b2_3290_, lean_object* v_keys_3291_, lean_object* v_vals_3292_, lean_object* v_heq_3293_, lean_object* v_i_3294_, lean_object* v_k_3295_){
_start:
{
uint8_t v_res_3296_; lean_object* v_r_3297_; 
v_res_3296_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(v_00_u03b2_3290_, v_keys_3291_, v_vals_3292_, v_heq_3293_, v_i_3294_, v_k_3295_);
lean_dec_ref(v_k_3295_);
lean_dec_ref(v_vals_3292_);
lean_dec_ref(v_keys_3291_);
v_r_3297_ = lean_box(v_res_3296_);
return v_r_3297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(lean_object* v_givenName_3298_, lean_object* v_auxDeclToFullName_3299_, lean_object* v___x_3300_, lean_object* v_givenNameView_3301_, lean_object* v_as_3302_, lean_object* v_i_3303_, lean_object* v_a_3304_){
_start:
{
lean_object* v___x_3305_; 
v___x_3305_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_3298_, v_auxDeclToFullName_3299_, v___x_3300_, v_givenNameView_3301_, v_as_3302_, v_i_3303_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___boxed(lean_object* v_givenName_3306_, lean_object* v_auxDeclToFullName_3307_, lean_object* v___x_3308_, lean_object* v_givenNameView_3309_, lean_object* v_as_3310_, lean_object* v_i_3311_, lean_object* v_a_3312_){
_start:
{
lean_object* v_res_3313_; 
v_res_3313_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(v_givenName_3306_, v_auxDeclToFullName_3307_, v___x_3308_, v_givenNameView_3309_, v_as_3310_, v_i_3311_, v_a_3312_);
lean_dec_ref(v_as_3310_);
lean_dec(v_auxDeclToFullName_3307_);
lean_dec(v_givenName_3306_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(lean_object* v_localDecl_x3f_3314_, lean_object* v_givenName_3315_, lean_object* v_as_3316_, lean_object* v_i_3317_, lean_object* v_a_3318_){
_start:
{
lean_object* v___x_3319_; 
v___x_3319_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_3314_, v_givenName_3315_, v_as_3316_, v_i_3317_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___boxed(lean_object* v_localDecl_x3f_3320_, lean_object* v_givenName_3321_, lean_object* v_as_3322_, lean_object* v_i_3323_, lean_object* v_a_3324_){
_start:
{
lean_object* v_res_3325_; 
v_res_3325_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(v_localDecl_x3f_3320_, v_givenName_3321_, v_as_3322_, v_i_3323_, v_a_3324_);
lean_dec_ref(v_as_3322_);
lean_dec(v_givenName_3321_);
lean_dec(v_localDecl_x3f_3320_);
return v_res_3325_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(lean_object* v_givenName_3326_, lean_object* v_auxDeclToFullName_3327_, lean_object* v___x_3328_, lean_object* v_givenNameView_3329_, lean_object* v_as_3330_, lean_object* v_i_3331_, lean_object* v_a_3332_){
_start:
{
lean_object* v___x_3333_; 
v___x_3333_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_3326_, v_auxDeclToFullName_3327_, v___x_3328_, v_givenNameView_3329_, v_as_3330_, v_i_3331_);
return v___x_3333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___boxed(lean_object* v_givenName_3334_, lean_object* v_auxDeclToFullName_3335_, lean_object* v___x_3336_, lean_object* v_givenNameView_3337_, lean_object* v_as_3338_, lean_object* v_i_3339_, lean_object* v_a_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(v_givenName_3334_, v_auxDeclToFullName_3335_, v___x_3336_, v_givenNameView_3337_, v_as_3338_, v_i_3339_, v_a_3340_);
lean_dec_ref(v_as_3338_);
lean_dec(v_auxDeclToFullName_3335_);
lean_dec(v_givenName_3334_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(lean_object* v_localDecl_x3f_3342_, lean_object* v_givenName_3343_, lean_object* v_as_3344_, lean_object* v_i_3345_, lean_object* v_a_3346_){
_start:
{
lean_object* v___x_3347_; 
v___x_3347_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_3342_, v_givenName_3343_, v_as_3344_, v_i_3345_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___boxed(lean_object* v_localDecl_x3f_3348_, lean_object* v_givenName_3349_, lean_object* v_as_3350_, lean_object* v_i_3351_, lean_object* v_a_3352_){
_start:
{
lean_object* v_res_3353_; 
v_res_3353_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(v_localDecl_x3f_3348_, v_givenName_3349_, v_as_3350_, v_i_3351_, v_a_3352_);
lean_dec_ref(v_as_3350_);
lean_dec(v_givenName_3349_);
lean_dec(v_localDecl_x3f_3348_);
return v_res_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(lean_object* v_opt_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v_opt_3354_, v___y_3357_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___boxed(lean_object* v_opt_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
lean_object* v_res_3367_; 
v_res_3367_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(v_opt_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_);
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
lean_dec_ref(v_opt_3361_);
return v_res_3367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(lean_object* v_opt_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_){
_start:
{
lean_object* v___x_3374_; 
v___x_3374_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v_opt_3368_, v___y_3371_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___boxed(lean_object* v_opt_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_){
_start:
{
lean_object* v_res_3381_; 
v_res_3381_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(v_opt_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_);
lean_dec(v___y_3379_);
lean_dec_ref(v___y_3378_);
lean_dec(v___y_3377_);
lean_dec_ref(v___y_3376_);
lean_dec_ref(v_opt_3375_);
return v_res_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg___lam__0(lean_object* v_declName_3382_, lean_object* v_entry_3383_, lean_object* v_inst_3384_, lean_object* v_inst_3385_, lean_object* v_inst_3386_, lean_object* v_env_3387_){
_start:
{
lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3388_ = l_Lean_Linter_deprecatedAttr;
v___x_3389_ = l_Lean_ParametricAttribute_setParam___redArg(v___x_3388_, v_env_3387_, v_declName_3382_, v_entry_3383_);
if (lean_obj_tag(v___x_3389_) == 0)
{
lean_object* v_a_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3399_; 
lean_dec_ref(v_inst_3386_);
v_a_3390_ = lean_ctor_get(v___x_3389_, 0);
v_isSharedCheck_3399_ = !lean_is_exclusive(v___x_3389_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3392_ = v___x_3389_;
v_isShared_3393_ = v_isSharedCheck_3399_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_a_3390_);
lean_dec(v___x_3389_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3399_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3395_; 
if (v_isShared_3393_ == 0)
{
lean_ctor_set_tag(v___x_3392_, 3);
v___x_3395_ = v___x_3392_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v_a_3390_);
v___x_3395_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; 
v___x_3396_ = l_Lean_MessageData_ofFormat(v___x_3395_);
v___x_3397_ = l_Lean_throwError___redArg(v_inst_3384_, v_inst_3385_, v___x_3396_);
return v___x_3397_;
}
}
}
else
{
lean_object* v_a_3400_; lean_object* v___x_3401_; 
lean_dec_ref(v_inst_3385_);
lean_dec_ref(v_inst_3384_);
v_a_3400_ = lean_ctor_get(v___x_3389_, 0);
lean_inc(v_a_3400_);
lean_dec_ref_known(v___x_3389_, 1);
v___x_3401_ = l_Lean_setEnv___redArg(v_inst_3386_, v_a_3400_);
return v___x_3401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg(lean_object* v_inst_3402_, lean_object* v_inst_3403_, lean_object* v_inst_3404_, lean_object* v_declName_3405_, lean_object* v_entry_3406_){
_start:
{
lean_object* v_toBind_3407_; lean_object* v_getEnv_3408_; lean_object* v___f_3409_; lean_object* v___x_3410_; 
v_toBind_3407_ = lean_ctor_get(v_inst_3402_, 1);
lean_inc(v_toBind_3407_);
v_getEnv_3408_ = lean_ctor_get(v_inst_3403_, 0);
lean_inc(v_getEnv_3408_);
v___f_3409_ = lean_alloc_closure((void*)(l_Lean_Linter_setDeprecated___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3409_, 0, v_declName_3405_);
lean_closure_set(v___f_3409_, 1, v_entry_3406_);
lean_closure_set(v___f_3409_, 2, v_inst_3402_);
lean_closure_set(v___f_3409_, 3, v_inst_3404_);
lean_closure_set(v___f_3409_, 4, v_inst_3403_);
v___x_3410_ = lean_apply_4(v_toBind_3407_, lean_box(0), lean_box(0), v_getEnv_3408_, v___f_3409_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated(lean_object* v_m_3411_, lean_object* v_inst_3412_, lean_object* v_inst_3413_, lean_object* v_inst_3414_, lean_object* v_declName_3415_, lean_object* v_entry_3416_){
_start:
{
lean_object* v___x_3417_; 
v___x_3417_ = l_Lean_Linter_setDeprecated___redArg(v_inst_3412_, v_inst_3413_, v_inst_3414_, v_declName_3415_, v_entry_3416_);
return v___x_3417_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_isDeprecated(lean_object* v_env_3418_, lean_object* v_declName_3419_){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
v___x_3420_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3421_ = l_Lean_Linter_deprecatedAttr;
v___x_3422_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3418_, v_declName_3419_);
v___x_3423_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3420_, v___x_3421_, v_env_3418_, v_declName_3419_, v___x_3422_);
lean_dec(v___x_3422_);
if (lean_obj_tag(v___x_3423_) == 0)
{
uint8_t v___x_3424_; 
v___x_3424_ = 0;
return v___x_3424_;
}
else
{
uint8_t v___x_3425_; 
lean_dec_ref_known(v___x_3423_, 1);
v___x_3425_ = 1;
return v___x_3425_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_isDeprecated___boxed(lean_object* v_env_3426_, lean_object* v_declName_3427_){
_start:
{
uint8_t v_res_3428_; lean_object* v_r_3429_; 
v_res_3428_ = l_Lean_Linter_isDeprecated(v_env_3426_, v_declName_3427_);
lean_dec_ref(v_env_3426_);
v_r_3429_ = lean_box(v_res_3428_);
return v_r_3429_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning___lam__0(lean_object* v_x_3430_){
_start:
{
lean_object* v___x_3431_; uint8_t v___x_3432_; 
v___x_3431_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3432_ = lean_name_eq(v_x_3430_, v___x_3431_);
return v___x_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___lam__0___boxed(lean_object* v_x_3433_){
_start:
{
uint8_t v_res_3434_; lean_object* v_r_3435_; 
v_res_3434_ = l_Lean_MessageData_isDeprecationWarning___lam__0(v_x_3433_);
lean_dec(v_x_3433_);
v_r_3435_ = lean_box(v_res_3434_);
return v_r_3435_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object* v_msg_3437_){
_start:
{
lean_object* v___f_3438_; uint8_t v___x_3439_; 
v___f_3438_ = ((lean_object*)(l_Lean_MessageData_isDeprecationWarning___closed__0));
v___x_3439_ = l_Lean_MessageData_hasTag(v___f_3438_, v_msg_3437_);
return v___x_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___boxed(lean_object* v_msg_3440_){
_start:
{
uint8_t v_res_3441_; lean_object* v_r_3442_; 
v_res_3441_ = l_Lean_MessageData_isDeprecationWarning(v_msg_3440_);
v_r_3442_ = lean_box(v_res_3441_);
return v_r_3442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName(lean_object* v_env_3443_, lean_object* v_declName_3444_){
_start:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3445_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3446_ = l_Lean_Linter_deprecatedAttr;
v___x_3447_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3443_, v_declName_3444_);
v___x_3448_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3445_, v___x_3446_, v_env_3443_, v_declName_3444_, v___x_3447_);
lean_dec(v___x_3447_);
if (lean_obj_tag(v___x_3448_) == 0)
{
lean_object* v___x_3449_; 
v___x_3449_ = lean_box(0);
return v___x_3449_;
}
else
{
lean_object* v_val_3450_; lean_object* v_newName_x3f_3451_; 
v_val_3450_ = lean_ctor_get(v___x_3448_, 0);
lean_inc(v_val_3450_);
lean_dec_ref_known(v___x_3448_, 1);
v_newName_x3f_3451_ = lean_ctor_get(v_val_3450_, 0);
lean_inc(v_newName_x3f_3451_);
lean_dec(v_val_3450_);
return v_newName_x3f_3451_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName___boxed(lean_object* v_env_3452_, lean_object* v_declName_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Lean_Linter_getDeprecatedNewName(v_env_3452_, v_declName_3453_);
lean_dec_ref(v_env_3452_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl(lean_object* v_x_3455_){
_start:
{
lean_object* v___x_3456_; 
v___x_3456_ = lean_obj_tag_nat(v_x_3455_);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl___boxed(lean_object* v_x_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l_Lean_Linter_DeprecationHint_ctorIdx___impl(v_x_3457_);
lean_dec(v_x_3457_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___redArg(lean_object* v_t_3459_, lean_object* v_k_3460_){
_start:
{
if (lean_obj_tag(v_t_3459_) == 2)
{
lean_object* v_mk_3461_; lean_object* v___x_3462_; 
v_mk_3461_ = lean_ctor_get(v_t_3459_, 0);
lean_inc_ref(v_mk_3461_);
lean_dec_ref_known(v_t_3459_, 1);
v___x_3462_ = lean_apply_1(v_k_3460_, v_mk_3461_);
return v___x_3462_;
}
else
{
lean_dec(v_t_3459_);
return v_k_3460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim(lean_object* v_motive_3463_, lean_object* v_ctorIdx_3464_, lean_object* v_t_3465_, lean_object* v_h_3466_, lean_object* v_k_3467_){
_start:
{
lean_object* v___x_3468_; 
v___x_3468_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3465_, v_k_3467_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___boxed(lean_object* v_motive_3469_, lean_object* v_ctorIdx_3470_, lean_object* v_t_3471_, lean_object* v_h_3472_, lean_object* v_k_3473_){
_start:
{
lean_object* v_res_3474_; 
v_res_3474_ = l_Lean_Linter_DeprecationHint_ctorElim(v_motive_3469_, v_ctorIdx_3470_, v_t_3471_, v_h_3472_, v_k_3473_);
lean_dec(v_ctorIdx_3470_);
return v_res_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim___redArg(lean_object* v_t_3475_, lean_object* v_none_3476_){
_start:
{
lean_object* v___x_3477_; 
v___x_3477_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3475_, v_none_3476_);
return v___x_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim(lean_object* v_motive_3478_, lean_object* v_t_3479_, lean_object* v_h_3480_, lean_object* v_none_3481_){
_start:
{
lean_object* v___x_3482_; 
v___x_3482_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3479_, v_none_3481_);
return v___x_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim___redArg(lean_object* v_t_3483_, lean_object* v_ident_3484_){
_start:
{
lean_object* v___x_3485_; 
v___x_3485_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3483_, v_ident_3484_);
return v___x_3485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim(lean_object* v_motive_3486_, lean_object* v_t_3487_, lean_object* v_h_3488_, lean_object* v_ident_3489_){
_start:
{
lean_object* v___x_3490_; 
v___x_3490_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3487_, v_ident_3489_);
return v___x_3490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim___redArg(lean_object* v_t_3491_, lean_object* v_custom_3492_){
_start:
{
lean_object* v___x_3493_; 
v___x_3493_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3491_, v_custom_3492_);
return v___x_3493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim(lean_object* v_motive_3494_, lean_object* v_t_3495_, lean_object* v_h_3496_, lean_object* v_custom_3497_){
_start:
{
lean_object* v___x_3498_; 
v___x_3498_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3495_, v_custom_3497_);
return v___x_3498_;
}
}
static lean_object* _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1(void){
_start:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; 
v___x_3500_ = ((lean_object*)(l_Lean_Linter_mkReplacementHint___redArg___closed__0));
v___x_3501_ = l_Lean_stringToMessageData(v___x_3500_);
return v___x_3501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg(lean_object* v_ref_3502_, lean_object* v_replacement_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_){
_start:
{
uint8_t v___x_3507_; lean_object* v___x_3508_; 
v___x_3507_ = 1;
v___x_3508_ = l_Lean_Syntax_getRange_x3f(v_ref_3502_, v___x_3507_);
if (lean_obj_tag(v___x_3508_) == 0)
{
lean_object* v___x_3509_; lean_object* v___x_3510_; 
lean_dec_ref(v_replacement_3503_);
lean_dec(v_ref_3502_);
v___x_3509_ = l_Lean_MessageData_nil;
v___x_3510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3510_, 0, v___x_3509_);
return v___x_3510_;
}
else
{
lean_object* v___x_3512_; uint8_t v_isShared_3513_; uint8_t v_isSharedCheck_3528_; 
v_isSharedCheck_3528_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3528_ == 0)
{
lean_object* v_unused_3529_; 
v_unused_3529_ = lean_ctor_get(v___x_3508_, 0);
lean_dec(v_unused_3529_);
v___x_3512_ = v___x_3508_;
v_isShared_3513_ = v_isSharedCheck_3528_;
goto v_resetjp_3511_;
}
else
{
lean_dec(v___x_3508_);
v___x_3512_ = lean_box(0);
v_isShared_3513_ = v_isSharedCheck_3528_;
goto v_resetjp_3511_;
}
v_resetjp_3511_:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; uint8_t v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3524_; 
v___x_3514_ = lean_obj_once(&l_Lean_Linter_mkReplacementHint___redArg___closed__1, &l_Lean_Linter_mkReplacementHint___redArg___closed__1_once, _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1);
v___x_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3515_, 0, v_replacement_3503_);
v___x_3516_ = lean_box(0);
v___x_3517_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3517_, 0, v___x_3515_);
lean_ctor_set(v___x_3517_, 1, v___x_3516_);
lean_ctor_set(v___x_3517_, 2, v___x_3516_);
lean_ctor_set(v___x_3517_, 3, v___x_3516_);
lean_ctor_set(v___x_3517_, 4, v___x_3516_);
lean_ctor_set(v___x_3517_, 5, v___x_3516_);
v___x_3518_ = 0;
v___x_3519_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3519_, 0, v___x_3517_);
lean_ctor_set(v___x_3519_, 1, v___x_3516_);
lean_ctor_set(v___x_3519_, 2, v___x_3516_);
lean_ctor_set_uint8(v___x_3519_, sizeof(void*)*3, v___x_3518_);
v___x_3520_ = lean_unsigned_to_nat(1u);
v___x_3521_ = lean_mk_empty_array_with_capacity(v___x_3520_);
v___x_3522_ = lean_array_push(v___x_3521_, v___x_3519_);
if (v_isShared_3513_ == 0)
{
lean_ctor_set(v___x_3512_, 0, v_ref_3502_);
v___x_3524_ = v___x_3512_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3527_; 
v_reuseFailAlloc_3527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3527_, 0, v_ref_3502_);
v___x_3524_ = v_reuseFailAlloc_3527_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
uint8_t v___x_3525_; lean_object* v___x_3526_; 
v___x_3525_ = 0;
v___x_3526_ = l_Lean_MessageData_hint(v___x_3514_, v___x_3522_, v___x_3524_, v___x_3516_, v___x_3525_, v_a_3504_, v_a_3505_);
lean_dec_ref(v___x_3522_);
return v___x_3526_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object* v_ref_3530_, lean_object* v_replacement_3531_, lean_object* v_a_3532_, lean_object* v_a_3533_, lean_object* v_a_3534_){
_start:
{
lean_object* v_res_3535_; 
v_res_3535_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3530_, v_replacement_3531_, v_a_3532_, v_a_3533_);
lean_dec(v_a_3533_);
lean_dec_ref(v_a_3532_);
return v_res_3535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint(lean_object* v_ref_3536_, lean_object* v_replacement_3537_, lean_object* v_a_3538_, lean_object* v_a_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_){
_start:
{
lean_object* v___x_3543_; 
v___x_3543_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3536_, v_replacement_3537_, v_a_3540_, v_a_3541_);
return v___x_3543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object* v_ref_3544_, lean_object* v_replacement_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_, lean_object* v_a_3549_, lean_object* v_a_3550_){
_start:
{
lean_object* v_res_3551_; 
v_res_3551_ = l_Lean_Linter_mkReplacementHint(v_ref_3544_, v_replacement_3545_, v_a_3546_, v_a_3547_, v_a_3548_, v_a_3549_);
lean_dec(v_a_3549_);
lean_dec_ref(v_a_3548_);
lean_dec(v_a_3547_);
lean_dec_ref(v_a_3546_);
return v_res_3551_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object* v_x_3552_, lean_object* v_x_3553_){
_start:
{
if (lean_obj_tag(v_x_3552_) == 0)
{
if (lean_obj_tag(v_x_3553_) == 0)
{
uint8_t v___x_3554_; 
v___x_3554_ = 1;
return v___x_3554_;
}
else
{
uint8_t v___x_3555_; 
v___x_3555_ = 0;
return v___x_3555_;
}
}
else
{
if (lean_obj_tag(v_x_3553_) == 0)
{
uint8_t v___x_3556_; 
v___x_3556_ = 0;
return v___x_3556_;
}
else
{
lean_object* v_head_3557_; lean_object* v_tail_3558_; lean_object* v_head_3559_; lean_object* v_tail_3560_; uint8_t v___x_3561_; 
v_head_3557_ = lean_ctor_get(v_x_3552_, 0);
v_tail_3558_ = lean_ctor_get(v_x_3552_, 1);
v_head_3559_ = lean_ctor_get(v_x_3553_, 0);
v_tail_3560_ = lean_ctor_get(v_x_3553_, 1);
v___x_3561_ = lean_string_dec_eq(v_head_3557_, v_head_3559_);
if (v___x_3561_ == 0)
{
return v___x_3561_;
}
else
{
v_x_3552_ = v_tail_3558_;
v_x_3553_ = v_tail_3560_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object* v_x_3563_, lean_object* v_x_3564_){
_start:
{
uint8_t v_res_3565_; lean_object* v_r_3566_; 
v_res_3565_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_x_3563_, v_x_3564_);
lean_dec(v_x_3564_);
lean_dec(v_x_3563_);
v_r_3566_ = lean_box(v_res_3565_);
return v_r_3566_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object* v_x_3567_, lean_object* v_x_3568_){
_start:
{
if (lean_obj_tag(v_x_3567_) == 0)
{
if (lean_obj_tag(v_x_3568_) == 0)
{
uint8_t v___x_3569_; 
v___x_3569_ = 1;
return v___x_3569_;
}
else
{
uint8_t v___x_3570_; 
v___x_3570_ = 0;
return v___x_3570_;
}
}
else
{
if (lean_obj_tag(v_x_3568_) == 0)
{
uint8_t v___x_3571_; 
v___x_3571_ = 0;
return v___x_3571_;
}
else
{
lean_object* v_head_3572_; lean_object* v_head_3573_; lean_object* v_tail_3574_; lean_object* v_tail_3575_; lean_object* v_fst_3576_; lean_object* v_snd_3577_; lean_object* v_fst_3578_; lean_object* v_snd_3579_; uint8_t v___x_3580_; 
v_head_3572_ = lean_ctor_get(v_x_3567_, 0);
v_head_3573_ = lean_ctor_get(v_x_3568_, 0);
v_tail_3574_ = lean_ctor_get(v_x_3567_, 1);
v_tail_3575_ = lean_ctor_get(v_x_3568_, 1);
v_fst_3576_ = lean_ctor_get(v_head_3572_, 0);
v_snd_3577_ = lean_ctor_get(v_head_3572_, 1);
v_fst_3578_ = lean_ctor_get(v_head_3573_, 0);
v_snd_3579_ = lean_ctor_get(v_head_3573_, 1);
v___x_3580_ = lean_name_eq(v_fst_3576_, v_fst_3578_);
if (v___x_3580_ == 0)
{
return v___x_3580_;
}
else
{
uint8_t v___x_3581_; 
v___x_3581_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_snd_3577_, v_snd_3579_);
if (v___x_3581_ == 0)
{
return v___x_3581_;
}
else
{
v_x_3567_ = v_tail_3574_;
v_x_3568_ = v_tail_3575_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object* v_x_3583_, lean_object* v_x_3584_){
_start:
{
uint8_t v_res_3585_; lean_object* v_r_3586_; 
v_res_3585_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_x_3583_, v_x_3584_);
lean_dec(v_x_3584_);
lean_dec(v_x_3583_);
v_r_3586_ = lean_box(v_res_3585_);
return v_r_3586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint(lean_object* v_declName_3587_, lean_object* v_newName_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_){
_start:
{
lean_object* v_ref_3594_; 
v_ref_3594_ = lean_ctor_get(v_a_3591_, 2);
if (lean_obj_tag(v_ref_3594_) == 3)
{
lean_object* v_val_3595_; uint8_t v___x_3596_; 
v_val_3595_ = lean_ctor_get(v_ref_3594_, 2);
v___x_3596_ = l_Lean_Name_hasMacroScopes(v_val_3595_);
if (v___x_3596_ == 0)
{
uint8_t v___x_3597_; lean_object* v___x_3598_; 
v___x_3597_ = 1;
lean_inc(v_val_3595_);
v___x_3598_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v_val_3595_, v___x_3597_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_);
if (lean_obj_tag(v___x_3598_) == 0)
{
lean_object* v_a_3599_; lean_object* v___x_3601_; uint8_t v_isShared_3602_; uint8_t v_isSharedCheck_3632_; 
v_a_3599_ = lean_ctor_get(v___x_3598_, 0);
v_isSharedCheck_3632_ = !lean_is_exclusive(v___x_3598_);
if (v_isSharedCheck_3632_ == 0)
{
v___x_3601_ = v___x_3598_;
v_isShared_3602_ = v_isSharedCheck_3632_;
goto v_resetjp_3600_;
}
else
{
lean_inc(v_a_3599_);
lean_dec(v___x_3598_);
v___x_3601_ = lean_box(0);
v_isShared_3602_ = v_isSharedCheck_3632_;
goto v_resetjp_3600_;
}
v_resetjp_3600_:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; uint8_t v___x_3606_; 
v___x_3603_ = lean_box(0);
v___x_3604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3604_, 0, v_declName_3587_);
lean_ctor_set(v___x_3604_, 1, v___x_3603_);
v___x_3605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3605_, 0, v___x_3604_);
lean_ctor_set(v___x_3605_, 1, v___x_3603_);
v___x_3606_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_a_3599_, v___x_3605_);
lean_dec_ref_known(v___x_3605_, 2);
lean_dec(v_a_3599_);
if (v___x_3606_ == 0)
{
lean_object* v___x_3607_; lean_object* v___x_3609_; 
lean_dec(v_newName_3588_);
v___x_3607_ = l_Lean_MessageData_nil;
if (v_isShared_3602_ == 0)
{
lean_ctor_set(v___x_3601_, 0, v___x_3607_);
v___x_3609_ = v___x_3601_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v___x_3607_);
v___x_3609_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
return v___x_3609_;
}
}
else
{
lean_object* v___x_3611_; 
lean_del_object(v___x_3601_);
v___x_3611_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_newName_3588_, v___x_3596_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_);
if (lean_obj_tag(v___x_3611_) == 0)
{
lean_object* v_a_3612_; lean_object* v___x_3614_; uint8_t v_isShared_3615_; uint8_t v_isSharedCheck_3623_; 
v_a_3612_ = lean_ctor_get(v___x_3611_, 0);
v_isSharedCheck_3623_ = !lean_is_exclusive(v___x_3611_);
if (v_isSharedCheck_3623_ == 0)
{
v___x_3614_ = v___x_3611_;
v_isShared_3615_ = v_isSharedCheck_3623_;
goto v_resetjp_3613_;
}
else
{
lean_inc(v_a_3612_);
lean_dec(v___x_3611_);
v___x_3614_ = lean_box(0);
v_isShared_3615_ = v_isSharedCheck_3623_;
goto v_resetjp_3613_;
}
v_resetjp_3613_:
{
if (lean_obj_tag(v_a_3612_) == 1)
{
lean_object* v_val_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; 
lean_del_object(v___x_3614_);
v_val_3616_ = lean_ctor_get(v_a_3612_, 0);
lean_inc(v_val_3616_);
lean_dec_ref_known(v_a_3612_, 1);
v___x_3617_ = l_Lean_Name_toString(v_val_3616_, v___x_3597_);
lean_inc_ref(v_ref_3594_);
v___x_3618_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3594_, v___x_3617_, v_a_3591_, v_a_3592_);
return v___x_3618_;
}
else
{
lean_object* v___x_3619_; lean_object* v___x_3621_; 
lean_dec(v_a_3612_);
v___x_3619_ = l_Lean_MessageData_nil;
if (v_isShared_3615_ == 0)
{
lean_ctor_set(v___x_3614_, 0, v___x_3619_);
v___x_3621_ = v___x_3614_;
goto v_reusejp_3620_;
}
else
{
lean_object* v_reuseFailAlloc_3622_; 
v_reuseFailAlloc_3622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3622_, 0, v___x_3619_);
v___x_3621_ = v_reuseFailAlloc_3622_;
goto v_reusejp_3620_;
}
v_reusejp_3620_:
{
return v___x_3621_;
}
}
}
}
else
{
lean_object* v_a_3624_; lean_object* v___x_3626_; uint8_t v_isShared_3627_; uint8_t v_isSharedCheck_3631_; 
v_a_3624_ = lean_ctor_get(v___x_3611_, 0);
v_isSharedCheck_3631_ = !lean_is_exclusive(v___x_3611_);
if (v_isSharedCheck_3631_ == 0)
{
v___x_3626_ = v___x_3611_;
v_isShared_3627_ = v_isSharedCheck_3631_;
goto v_resetjp_3625_;
}
else
{
lean_inc(v_a_3624_);
lean_dec(v___x_3611_);
v___x_3626_ = lean_box(0);
v_isShared_3627_ = v_isSharedCheck_3631_;
goto v_resetjp_3625_;
}
v_resetjp_3625_:
{
lean_object* v___x_3629_; 
if (v_isShared_3627_ == 0)
{
v___x_3629_ = v___x_3626_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v_a_3624_);
v___x_3629_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
return v___x_3629_;
}
}
}
}
}
}
else
{
lean_object* v_a_3633_; lean_object* v___x_3635_; uint8_t v_isShared_3636_; uint8_t v_isSharedCheck_3640_; 
lean_dec(v_newName_3588_);
lean_dec(v_declName_3587_);
v_a_3633_ = lean_ctor_get(v___x_3598_, 0);
v_isSharedCheck_3640_ = !lean_is_exclusive(v___x_3598_);
if (v_isSharedCheck_3640_ == 0)
{
v___x_3635_ = v___x_3598_;
v_isShared_3636_ = v_isSharedCheck_3640_;
goto v_resetjp_3634_;
}
else
{
lean_inc(v_a_3633_);
lean_dec(v___x_3598_);
v___x_3635_ = lean_box(0);
v_isShared_3636_ = v_isSharedCheck_3640_;
goto v_resetjp_3634_;
}
v_resetjp_3634_:
{
lean_object* v___x_3638_; 
if (v_isShared_3636_ == 0)
{
v___x_3638_ = v___x_3635_;
goto v_reusejp_3637_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v_a_3633_);
v___x_3638_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3637_;
}
v_reusejp_3637_:
{
return v___x_3638_;
}
}
}
}
else
{
lean_object* v___x_3641_; lean_object* v___x_3642_; 
lean_dec(v_newName_3588_);
lean_dec(v_declName_3587_);
v___x_3641_ = l_Lean_MessageData_nil;
v___x_3642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3642_, 0, v___x_3641_);
return v___x_3642_;
}
}
else
{
lean_object* v___x_3643_; lean_object* v___x_3644_; 
lean_dec(v_newName_3588_);
lean_dec(v_declName_3587_);
v___x_3643_ = l_Lean_MessageData_nil;
v___x_3644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3644_, 0, v___x_3643_);
return v___x_3644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object* v_declName_3645_, lean_object* v_newName_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_){
_start:
{
lean_object* v_res_3652_; 
v_res_3652_ = l_Lean_Linter_mkIdentHint(v_declName_3645_, v_newName_3646_, v_a_3647_, v_a_3648_, v_a_3649_, v_a_3650_);
lean_dec(v_a_3650_);
lean_dec_ref(v_a_3649_);
lean_dec(v_a_3648_);
lean_dec_ref(v_a_3647_);
return v_res_3652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object* v_a_3653_, lean_object* v_b_3654_){
_start:
{
lean_object* v_countdown_3655_; lean_object* v_inner_3656_; lean_object* v___x_3658_; uint8_t v_isShared_3659_; uint8_t v_isSharedCheck_3679_; 
v_countdown_3655_ = lean_ctor_get(v_a_3653_, 0);
v_inner_3656_ = lean_ctor_get(v_a_3653_, 1);
v_isSharedCheck_3679_ = !lean_is_exclusive(v_a_3653_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3658_ = v_a_3653_;
v_isShared_3659_ = v_isSharedCheck_3679_;
goto v_resetjp_3657_;
}
else
{
lean_inc(v_inner_3656_);
lean_inc(v_countdown_3655_);
lean_dec(v_a_3653_);
v___x_3658_ = lean_box(0);
v_isShared_3659_ = v_isSharedCheck_3679_;
goto v_resetjp_3657_;
}
v_resetjp_3657_:
{
lean_object* v___x_3660_; lean_object* v_it_3662_; lean_object* v_out_3663_; uint8_t v___x_3670_; 
v___x_3660_ = lean_unsigned_to_nat(1u);
v___x_3670_ = lean_nat_dec_eq(v_countdown_3655_, v___x_3660_);
if (v___x_3670_ == 0)
{
switch(lean_obj_tag(v_inner_3656_))
{
case 0:
{
lean_del_object(v___x_3658_);
lean_dec(v_countdown_3655_);
return v_b_3654_;
}
case 1:
{
lean_object* v_pre_3671_; lean_object* v_str_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; 
v_pre_3671_ = lean_ctor_get(v_inner_3656_, 0);
lean_inc(v_pre_3671_);
v_str_3672_ = lean_ctor_get(v_inner_3656_, 1);
lean_inc_ref(v_str_3672_);
lean_dec_ref_known(v_inner_3656_, 2);
v___x_3673_ = lean_box(0);
v___x_3674_ = l_Lean_Name_str___override(v___x_3673_, v_str_3672_);
v_it_3662_ = v_pre_3671_;
v_out_3663_ = v___x_3674_;
goto v___jp_3661_;
}
default: 
{
lean_object* v_pre_3675_; lean_object* v_i_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; 
v_pre_3675_ = lean_ctor_get(v_inner_3656_, 0);
lean_inc(v_pre_3675_);
v_i_3676_ = lean_ctor_get(v_inner_3656_, 1);
lean_inc(v_i_3676_);
lean_dec_ref_known(v_inner_3656_, 2);
v___x_3677_ = lean_box(0);
v___x_3678_ = l_Lean_Name_num___override(v___x_3677_, v_i_3676_);
v_it_3662_ = v_pre_3675_;
v_out_3663_ = v___x_3678_;
goto v___jp_3661_;
}
}
}
else
{
lean_del_object(v___x_3658_);
lean_dec(v_inner_3656_);
lean_dec(v_countdown_3655_);
return v_b_3654_;
}
v___jp_3661_:
{
lean_object* v___x_3664_; lean_object* v___x_3666_; 
v___x_3664_ = lean_nat_sub(v_countdown_3655_, v___x_3660_);
lean_dec(v_countdown_3655_);
if (v_isShared_3659_ == 0)
{
lean_ctor_set(v___x_3658_, 1, v_it_3662_);
lean_ctor_set(v___x_3658_, 0, v___x_3664_);
v___x_3666_ = v___x_3658_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v___x_3664_);
lean_ctor_set(v_reuseFailAlloc_3669_, 1, v_it_3662_);
v___x_3666_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
lean_object* v___x_3667_; 
v___x_3667_ = lean_array_push(v_b_3654_, v_out_3663_);
v_a_3653_ = v___x_3666_;
v_b_3654_ = v___x_3667_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object* v_o_3680_, lean_object* v___y_3681_){
_start:
{
lean_object* v___x_3683_; lean_object* v_env_3684_; lean_object* v___x_3685_; lean_object* v_toEnvExtension_3686_; lean_object* v_asyncMode_3687_; lean_object* v___x_3688_; uint8_t v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v_state_3692_; lean_object* v_merged_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3701_; 
v___x_3683_ = lean_st_ref_get(v___y_3681_);
v_env_3684_ = lean_ctor_get(v___x_3683_, 0);
lean_inc_ref(v_env_3684_);
lean_dec(v___x_3683_);
v___x_3685_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_3686_ = lean_ctor_get(v___x_3685_, 0);
v_asyncMode_3687_ = lean_ctor_get(v_toEnvExtension_3686_, 2);
v___x_3688_ = lean_box(0);
v___x_3689_ = 0;
v___x_3690_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0);
v___x_3691_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3690_, v_toEnvExtension_3686_, v_env_3684_, v_asyncMode_3687_, v___x_3688_, v___x_3689_);
lean_dec_ref(v_env_3684_);
v_state_3692_ = lean_ctor_get(v___x_3691_, 1);
lean_inc(v_state_3692_);
lean_dec(v___x_3691_);
v_merged_3693_ = lean_ctor_get(v_state_3692_, 0);
v_isSharedCheck_3701_ = !lean_is_exclusive(v_state_3692_);
if (v_isSharedCheck_3701_ == 0)
{
lean_object* v_unused_3702_; 
v_unused_3702_ = lean_ctor_get(v_state_3692_, 1);
lean_dec(v_unused_3702_);
v___x_3695_ = v_state_3692_;
v_isShared_3696_ = v_isSharedCheck_3701_;
goto v_resetjp_3694_;
}
else
{
lean_inc(v_merged_3693_);
lean_dec(v_state_3692_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3701_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
lean_object* v___x_3698_; 
if (v_isShared_3696_ == 0)
{
lean_ctor_set(v___x_3695_, 1, v_merged_3693_);
lean_ctor_set(v___x_3695_, 0, v_o_3680_);
v___x_3698_ = v___x_3695_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v_o_3680_);
lean_ctor_set(v_reuseFailAlloc_3700_, 1, v_merged_3693_);
v___x_3698_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
lean_object* v___x_3699_; 
v___x_3699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3699_, 0, v___x_3698_);
return v___x_3699_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object* v_o_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_){
_start:
{
lean_object* v_res_3706_; 
v_res_3706_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3703_, v___y_3704_);
lean_dec(v___y_3704_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_){
_start:
{
lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3712_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3709_);
v___x_3713_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v___x_3712_, v___y_3710_);
return v___x_3713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0___boxed(lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_){
_start:
{
lean_object* v_res_3719_; 
v_res_3719_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v___y_3714_, v___y_3715_, v___y_3716_, v___y_3717_);
lean_dec(v___y_3717_);
lean_dec_ref(v___y_3716_);
lean_dec(v___y_3715_);
lean_dec_ref(v___y_3714_);
return v_res_3719_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__1(void){
_start:
{
lean_object* v___x_3721_; lean_object* v___x_3722_; 
v___x_3721_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__0));
v___x_3722_ = l_Lean_stringToMessageData(v___x_3721_);
return v___x_3722_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__3(void){
_start:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; 
v___x_3724_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__2));
v___x_3725_ = l_Lean_stringToMessageData(v___x_3724_);
return v___x_3725_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__5(void){
_start:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; 
v___x_3727_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__4));
v___x_3728_ = l_Lean_stringToMessageData(v___x_3727_);
return v___x_3728_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__7(void){
_start:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; 
v___x_3730_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__6));
v___x_3731_ = l_Lean_stringToMessageData(v___x_3730_);
return v___x_3731_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__9(void){
_start:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; 
v___x_3733_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__8));
v___x_3734_ = l_Lean_stringToMessageData(v___x_3733_);
return v___x_3734_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__11(void){
_start:
{
lean_object* v___x_3737_; lean_object* v___x_3738_; 
v___x_3737_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__10));
v___x_3738_ = l_Lean_MessageData_ofFormat(v___x_3737_);
return v___x_3738_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__13(void){
_start:
{
lean_object* v___x_3740_; lean_object* v___x_3741_; 
v___x_3740_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__12));
v___x_3741_ = l_Lean_stringToMessageData(v___x_3740_);
return v___x_3741_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__15(void){
_start:
{
lean_object* v___x_3743_; lean_object* v___x_3744_; 
v___x_3743_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__14));
v___x_3744_ = l_Lean_stringToMessageData(v___x_3743_);
return v___x_3744_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__17(void){
_start:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; 
v___x_3746_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__16));
v___x_3747_ = l_Lean_stringToMessageData(v___x_3746_);
return v___x_3747_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__19(void){
_start:
{
lean_object* v___x_3749_; lean_object* v___x_3750_; 
v___x_3749_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__18));
v___x_3750_ = l_Lean_stringToMessageData(v___x_3749_);
return v___x_3750_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__21(void){
_start:
{
lean_object* v___x_3752_; lean_object* v___x_3753_; 
v___x_3752_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__20));
v___x_3753_ = l_Lean_stringToMessageData(v___x_3752_);
return v___x_3753_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__23(void){
_start:
{
lean_object* v___x_3755_; lean_object* v___x_3756_; 
v___x_3755_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__22));
v___x_3756_ = l_Lean_stringToMessageData(v___x_3755_);
return v___x_3756_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__25(void){
_start:
{
lean_object* v___x_3758_; lean_object* v___x_3759_; 
v___x_3758_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__24));
v___x_3759_ = l_Lean_stringToMessageData(v___x_3758_);
return v___x_3759_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__27(void){
_start:
{
lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3761_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__26));
v___x_3762_ = l_Lean_stringToMessageData(v___x_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated(lean_object* v_declName_3763_, lean_object* v_hint_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_){
_start:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v_a_3772_; lean_object* v___x_3774_; uint8_t v_isShared_3775_; uint8_t v_isSharedCheck_3970_; 
v___x_3770_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3771_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_);
v_a_3772_ = lean_ctor_get(v___x_3771_, 0);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___x_3771_);
if (v_isSharedCheck_3970_ == 0)
{
v___x_3774_ = v___x_3771_;
v_isShared_3775_ = v_isSharedCheck_3970_;
goto v_resetjp_3773_;
}
else
{
lean_inc(v_a_3772_);
lean_dec(v___x_3771_);
v___x_3774_ = lean_box(0);
v_isShared_3775_ = v_isSharedCheck_3970_;
goto v_resetjp_3773_;
}
v_resetjp_3773_:
{
lean_object* v___x_3776_; uint8_t v___x_3777_; lean_object* v_extraMsg_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; 
v___x_3776_ = l_Lean_Linter_linter_deprecated;
v___x_3777_ = l_Lean_Linter_getLinterValue(v___x_3776_, v_a_3772_);
lean_dec(v_a_3772_);
if (v___x_3777_ == 0)
{
lean_object* v___x_3793_; lean_object* v___x_3795_; 
lean_dec(v_hint_3764_);
lean_dec(v_declName_3763_);
v___x_3793_ = lean_box(0);
if (v_isShared_3775_ == 0)
{
lean_ctor_set(v___x_3774_, 0, v___x_3793_);
v___x_3795_ = v___x_3774_;
goto v_reusejp_3794_;
}
else
{
lean_object* v_reuseFailAlloc_3796_; 
v_reuseFailAlloc_3796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3796_, 0, v___x_3793_);
v___x_3795_ = v_reuseFailAlloc_3796_;
goto v_reusejp_3794_;
}
v_reusejp_3794_:
{
return v___x_3795_;
}
}
else
{
lean_object* v___x_3797_; lean_object* v_env_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; 
v___x_3797_ = lean_st_ref_get(v_a_3768_);
v_env_3798_ = lean_ctor_get(v___x_3797_, 0);
lean_inc_ref(v_env_3798_);
lean_dec(v___x_3797_);
v___x_3799_ = l_Lean_Linter_deprecatedAttr;
v___x_3800_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3798_, v_declName_3763_);
lean_inc(v_declName_3763_);
v___x_3801_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3770_, v___x_3799_, v_env_3798_, v_declName_3763_, v___x_3800_);
lean_dec(v___x_3800_);
lean_dec_ref(v_env_3798_);
if (lean_obj_tag(v___x_3801_) == 1)
{
lean_object* v_val_3802_; lean_object* v_text_x3f_3803_; 
lean_del_object(v___x_3774_);
v_val_3802_ = lean_ctor_get(v___x_3801_, 0);
lean_inc(v_val_3802_);
lean_dec_ref_known(v___x_3801_, 1);
v_text_x3f_3803_ = lean_ctor_get(v_val_3802_, 1);
if (lean_obj_tag(v_text_x3f_3803_) == 0)
{
lean_object* v_newName_x3f_3804_; 
v_newName_x3f_3804_ = lean_ctor_get(v_val_3802_, 0);
lean_inc(v_newName_x3f_3804_);
lean_dec(v_val_3802_);
if (lean_obj_tag(v_newName_x3f_3804_) == 0)
{
lean_object* v___x_3805_; 
lean_dec(v_hint_3764_);
v___x_3805_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12);
v_extraMsg_3779_ = v___x_3805_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
v___y_3782_ = v_a_3767_;
v___y_3783_ = v_a_3768_;
goto v___jp_3778_;
}
else
{
lean_object* v_val_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v_env_3813_; uint8_t v___x_3814_; lean_object* v___x_3815_; 
v_val_3806_ = lean_ctor_get(v_newName_x3f_3804_, 0);
lean_inc_n(v_val_3806_, 2);
lean_dec_ref_known(v_newName_x3f_3804_, 1);
v___x_3807_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__3, &l_Lean_Linter_checkDeprecated___closed__3_once, _init_l_Lean_Linter_checkDeprecated___closed__3);
v___x_3808_ = l_Lean_MessageData_ofConstName(v_val_3806_, v___x_3777_);
lean_inc_ref(v___x_3808_);
v___x_3809_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3809_, 0, v___x_3807_);
lean_ctor_set(v___x_3809_, 1, v___x_3808_);
v___x_3810_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3811_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3811_, 0, v___x_3809_);
lean_ctor_set(v___x_3811_, 1, v___x_3810_);
v___x_3812_ = lean_st_ref_get(v_a_3768_);
v_env_3813_ = lean_ctor_get(v___x_3812_, 0);
lean_inc_ref(v_env_3813_);
lean_dec(v___x_3812_);
v___x_3814_ = 0;
v___x_3815_ = l_Lean_Environment_findConstVal_x3f(v_env_3813_, v_declName_3763_, v___x_3814_);
if (lean_obj_tag(v___x_3815_) == 1)
{
lean_object* v_val_3816_; lean_object* v___x_3817_; 
v_val_3816_ = lean_ctor_get(v___x_3815_, 0);
lean_inc(v_val_3816_);
lean_dec_ref_known(v___x_3815_, 1);
v___x_3817_ = l_Lean_Environment_findConstVal_x3f(v_env_3813_, v_val_3806_, v___x_3814_);
if (lean_obj_tag(v___x_3817_) == 1)
{
lean_object* v_val_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; 
v_val_3818_ = lean_ctor_get(v___x_3817_, 0);
lean_inc(v_val_3818_);
lean_dec_ref_known(v___x_3817_, 1);
v___x_3819_ = l_Lean_Name_getPrefix(v_declName_3763_);
v___x_3820_ = l_Lean_Name_getPrefix(v_val_3806_);
v___x_3821_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_3816_, v_val_3818_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_);
if (lean_obj_tag(v___x_3821_) == 0)
{
lean_object* v_a_3822_; lean_object* v_msg_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v___y_3886_; lean_object* v_msg_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; uint8_t v___x_3942_; 
v_a_3822_ = lean_ctor_get(v___x_3821_, 0);
lean_inc(v_a_3822_);
lean_dec_ref_known(v___x_3821_, 1);
v___x_3942_ = lean_unbox(v_a_3822_);
if (v___x_3942_ == 0)
{
lean_object* v_type_3943_; lean_object* v_type_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v_type_3943_ = lean_ctor_get(v_val_3818_, 2);
lean_inc_ref(v_type_3943_);
lean_dec(v_val_3818_);
v_type_3944_ = lean_ctor_get(v_val_3816_, 2);
lean_inc_ref(v_type_3944_);
lean_dec(v_val_3816_);
v___x_3945_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3946_ = l_Lean_indentExpr(v_type_3943_);
v___x_3947_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3945_);
lean_ctor_set(v___x_3947_, 1, v___x_3946_);
v___x_3948_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3949_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3947_);
lean_ctor_set(v___x_3949_, 1, v___x_3948_);
v___x_3950_ = l_Lean_indentExpr(v_type_3944_);
v___x_3951_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3949_);
lean_ctor_set(v___x_3951_, 1, v___x_3950_);
v___x_3952_ = l_Lean_MessageData_note(v___x_3951_);
v___x_3953_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3811_);
lean_ctor_set(v___x_3953_, 1, v___x_3952_);
v_msg_3894_ = v___x_3953_;
v___y_3895_ = v_a_3765_;
v___y_3896_ = v_a_3766_;
v___y_3897_ = v_a_3767_;
v___y_3898_ = v_a_3768_;
goto v___jp_3893_;
}
else
{
lean_dec(v_val_3818_);
lean_dec(v_val_3816_);
v_msg_3894_ = v___x_3811_;
v___y_3895_ = v_a_3765_;
v___y_3896_ = v_a_3766_;
v___y_3897_ = v_a_3767_;
v___y_3898_ = v_a_3768_;
goto v___jp_3893_;
}
v___jp_3823_:
{
uint8_t v___x_3829_; 
v___x_3829_ = lean_unbox(v_a_3822_);
lean_dec(v_a_3822_);
if (v___x_3829_ == 0)
{
lean_dec(v_val_3806_);
lean_dec(v_hint_3764_);
v_extraMsg_3779_ = v_msg_3824_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
v___y_3782_ = v___y_3827_;
v___y_3783_ = v___y_3828_;
goto v___jp_3778_;
}
else
{
switch(lean_obj_tag(v_hint_3764_))
{
case 0:
{
lean_dec(v_val_3806_);
v_extraMsg_3779_ = v_msg_3824_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
v___y_3782_ = v___y_3827_;
v___y_3783_ = v___y_3828_;
goto v___jp_3778_;
}
case 1:
{
lean_object* v___x_3830_; 
lean_inc(v_declName_3763_);
v___x_3830_ = l_Lean_Linter_mkIdentHint(v_declName_3763_, v_val_3806_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_);
if (lean_obj_tag(v___x_3830_) == 0)
{
lean_object* v_a_3831_; lean_object* v___x_3832_; 
v_a_3831_ = lean_ctor_get(v___x_3830_, 0);
lean_inc(v_a_3831_);
lean_dec_ref_known(v___x_3830_, 1);
v___x_3832_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3832_, 0, v_msg_3824_);
lean_ctor_set(v___x_3832_, 1, v_a_3831_);
v_extraMsg_3779_ = v___x_3832_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
v___y_3782_ = v___y_3827_;
v___y_3783_ = v___y_3828_;
goto v___jp_3778_;
}
else
{
lean_object* v_a_3833_; lean_object* v___x_3835_; uint8_t v_isShared_3836_; uint8_t v_isSharedCheck_3840_; 
lean_dec_ref(v_msg_3824_);
lean_dec(v_declName_3763_);
v_a_3833_ = lean_ctor_get(v___x_3830_, 0);
v_isSharedCheck_3840_ = !lean_is_exclusive(v___x_3830_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3835_ = v___x_3830_;
v_isShared_3836_ = v_isSharedCheck_3840_;
goto v_resetjp_3834_;
}
else
{
lean_inc(v_a_3833_);
lean_dec(v___x_3830_);
v___x_3835_ = lean_box(0);
v_isShared_3836_ = v_isSharedCheck_3840_;
goto v_resetjp_3834_;
}
v_resetjp_3834_:
{
lean_object* v___x_3838_; 
if (v_isShared_3836_ == 0)
{
v___x_3838_ = v___x_3835_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v_a_3833_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
return v___x_3838_;
}
}
}
}
default: 
{
lean_object* v_mk_3841_; lean_object* v___x_3842_; 
v_mk_3841_ = lean_ctor_get(v_hint_3764_, 0);
lean_inc_ref(v_mk_3841_);
lean_dec_ref_known(v_hint_3764_, 1);
lean_inc(v___y_3828_);
lean_inc_ref(v___y_3827_);
lean_inc(v___y_3826_);
lean_inc_ref(v___y_3825_);
v___x_3842_ = lean_apply_6(v_mk_3841_, v_val_3806_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, lean_box(0));
if (lean_obj_tag(v___x_3842_) == 0)
{
lean_object* v_a_3843_; lean_object* v___x_3844_; 
v_a_3843_ = lean_ctor_get(v___x_3842_, 0);
lean_inc(v_a_3843_);
lean_dec_ref_known(v___x_3842_, 1);
v___x_3844_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3844_, 0, v_msg_3824_);
lean_ctor_set(v___x_3844_, 1, v_a_3843_);
v_extraMsg_3779_ = v___x_3844_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
v___y_3782_ = v___y_3827_;
v___y_3783_ = v___y_3828_;
goto v___jp_3778_;
}
else
{
lean_object* v_a_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3852_; 
lean_dec_ref(v_msg_3824_);
lean_dec(v_declName_3763_);
v_a_3845_ = lean_ctor_get(v___x_3842_, 0);
v_isSharedCheck_3852_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3852_ == 0)
{
v___x_3847_ = v___x_3842_;
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_a_3845_);
lean_dec(v___x_3842_);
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
}
}
}
v___jp_3853_:
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; 
v___x_3860_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3861_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3861_, 0, v___x_3860_);
lean_ctor_set(v___x_3861_, 1, v___x_3808_);
v___x_3862_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__5, &l_Lean_Linter_checkDeprecated___closed__5_once, _init_l_Lean_Linter_checkDeprecated___closed__5);
v___x_3863_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3863_, 0, v___x_3861_);
lean_ctor_set(v___x_3863_, 1, v___x_3862_);
v___x_3864_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3864_, 0, v___x_3863_);
lean_ctor_set(v___x_3864_, 1, v___y_3859_);
v___x_3865_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__7, &l_Lean_Linter_checkDeprecated___closed__7_once, _init_l_Lean_Linter_checkDeprecated___closed__7);
v___x_3866_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3866_, 0, v___x_3864_);
lean_ctor_set(v___x_3866_, 1, v___x_3865_);
v___x_3867_ = l_Lean_MessageData_ofName(v___x_3820_);
v___x_3868_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3868_, 0, v___x_3866_);
lean_ctor_set(v___x_3868_, 1, v___x_3867_);
v___x_3869_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__9, &l_Lean_Linter_checkDeprecated___closed__9_once, _init_l_Lean_Linter_checkDeprecated___closed__9);
v___x_3870_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3868_);
lean_ctor_set(v___x_3870_, 1, v___x_3869_);
v___x_3871_ = l_Lean_MessageData_note(v___x_3870_);
v___x_3872_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3872_, 0, v___y_3854_);
lean_ctor_set(v___x_3872_, 1, v___x_3871_);
v_msg_3824_ = v___x_3872_;
v___y_3825_ = v___y_3857_;
v___y_3826_ = v___y_3856_;
v___y_3827_ = v___y_3858_;
v___y_3828_ = v___y_3855_;
goto v___jp_3823_;
}
v___jp_3873_:
{
lean_object* v___x_3879_; 
v___x_3879_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__11, &l_Lean_Linter_checkDeprecated___closed__11_once, _init_l_Lean_Linter_checkDeprecated___closed__11);
v___y_3854_ = v___y_3874_;
v___y_3855_ = v___y_3875_;
v___y_3856_ = v___y_3877_;
v___y_3857_ = v___y_3876_;
v___y_3858_ = v___y_3878_;
v___y_3859_ = v___x_3879_;
goto v___jp_3853_;
}
v___jp_3880_:
{
lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3887_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__13, &l_Lean_Linter_checkDeprecated___closed__13_once, _init_l_Lean_Linter_checkDeprecated___closed__13);
v___x_3888_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3888_, 0, v___x_3887_);
lean_ctor_set(v___x_3888_, 1, v___y_3886_);
v___x_3889_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__15, &l_Lean_Linter_checkDeprecated___closed__15_once, _init_l_Lean_Linter_checkDeprecated___closed__15);
v___x_3890_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3888_);
lean_ctor_set(v___x_3890_, 1, v___x_3889_);
v___x_3891_ = l_Lean_MessageData_note(v___x_3890_);
v___x_3892_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3892_, 0, v___y_3881_);
lean_ctor_set(v___x_3892_, 1, v___x_3891_);
v_msg_3824_ = v___x_3892_;
v___y_3825_ = v___y_3884_;
v___y_3826_ = v___y_3883_;
v___y_3827_ = v___y_3885_;
v___y_3828_ = v___y_3882_;
goto v___jp_3823_;
}
v___jp_3893_:
{
uint8_t v___x_3899_; 
v___x_3899_ = l_Lean_Name_isAnonymous(v___x_3819_);
if (v___x_3899_ == 0)
{
uint8_t v___x_3900_; 
v___x_3900_ = lean_name_eq(v___x_3819_, v___x_3820_);
lean_dec(v___x_3819_);
if (v___x_3900_ == 0)
{
lean_dec(v___x_3820_);
lean_dec_ref(v_env_3813_);
lean_dec_ref(v___x_3808_);
if (lean_obj_tag(v_declName_3763_) == 1)
{
lean_object* v_str_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v_str_3901_ = lean_ctor_get(v_declName_3763_, 1);
v___x_3902_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__17, &l_Lean_Linter_checkDeprecated___closed__17_once, _init_l_Lean_Linter_checkDeprecated___closed__17);
lean_inc_ref(v_str_3901_);
v___x_3903_ = l_Lean_stringToMessageData(v_str_3901_);
v___x_3904_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3902_);
lean_ctor_set(v___x_3904_, 1, v___x_3903_);
v___x_3905_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__19, &l_Lean_Linter_checkDeprecated___closed__19_once, _init_l_Lean_Linter_checkDeprecated___closed__19);
v___x_3906_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3906_, 0, v___x_3904_);
lean_ctor_set(v___x_3906_, 1, v___x_3905_);
lean_inc(v_val_3806_);
v___x_3907_ = l_Lean_MessageData_ofConstName(v_val_3806_, v___x_3899_);
v___x_3908_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3908_, 0, v___x_3906_);
lean_ctor_set(v___x_3908_, 1, v___x_3907_);
v___x_3909_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__21, &l_Lean_Linter_checkDeprecated___closed__21_once, _init_l_Lean_Linter_checkDeprecated___closed__21);
v___x_3910_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3910_, 0, v___x_3908_);
lean_ctor_set(v___x_3910_, 1, v___x_3909_);
v___y_3881_ = v_msg_3894_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3896_;
v___y_3884_ = v___y_3895_;
v___y_3885_ = v___y_3897_;
v___y_3886_ = v___x_3910_;
goto v___jp_3880_;
}
else
{
lean_object* v___x_3911_; 
v___x_3911_ = l_Lean_MessageData_nil;
v___y_3881_ = v_msg_3894_;
v___y_3882_ = v___y_3898_;
v___y_3883_ = v___y_3896_;
v___y_3884_ = v___y_3895_;
v___y_3885_ = v___y_3897_;
v___y_3886_ = v___x_3911_;
goto v___jp_3880_;
}
}
else
{
uint8_t v___x_3912_; 
lean_inc(v_declName_3763_);
v___x_3912_ = l_Lean_isProtected(v_env_3813_, v_declName_3763_);
if (v___x_3912_ == 0)
{
uint8_t v___x_3913_; 
lean_inc(v_val_3806_);
v___x_3913_ = l_Lean_isProtected(v_env_3813_, v_val_3806_);
lean_dec_ref(v_env_3813_);
if (v___x_3913_ == 0)
{
lean_dec(v___x_3820_);
lean_dec_ref(v___x_3808_);
v_msg_3824_ = v_msg_3894_;
v___y_3825_ = v___y_3895_;
v___y_3826_ = v___y_3896_;
v___y_3827_ = v___y_3897_;
v___y_3828_ = v___y_3898_;
goto v___jp_3823_;
}
else
{
lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; 
v___x_3914_ = l_Lean_Name_revIter(v___x_3820_);
v___x_3915_ = lean_unsigned_to_nat(3u);
v___x_3916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3916_, 0, v___x_3915_);
lean_ctor_set(v___x_3916_, 1, v___x_3914_);
v___x_3917_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_3918_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v___x_3916_, v___x_3917_);
v___x_3919_ = lean_array_to_list(v___x_3918_);
if (lean_obj_tag(v___x_3919_) == 1)
{
lean_object* v_tail_3920_; 
v_tail_3920_ = lean_ctor_get(v___x_3919_, 1);
lean_inc(v_tail_3920_);
if (lean_obj_tag(v_tail_3920_) == 1)
{
lean_object* v_tail_3921_; lean_object* v___x_3923_; uint8_t v_isShared_3924_; uint8_t v_isSharedCheck_3940_; 
v_tail_3921_ = lean_ctor_get(v_tail_3920_, 1);
v_isSharedCheck_3940_ = !lean_is_exclusive(v_tail_3920_);
if (v_isSharedCheck_3940_ == 0)
{
lean_object* v_unused_3941_; 
v_unused_3941_ = lean_ctor_get(v_tail_3920_, 0);
lean_dec(v_unused_3941_);
v___x_3923_ = v_tail_3920_;
v_isShared_3924_ = v_isSharedCheck_3940_;
goto v_resetjp_3922_;
}
else
{
lean_inc(v_tail_3921_);
lean_dec(v_tail_3920_);
v___x_3923_ = lean_box(0);
v_isShared_3924_ = v_isSharedCheck_3940_;
goto v_resetjp_3922_;
}
v_resetjp_3922_:
{
if (lean_obj_tag(v_tail_3921_) == 0)
{
lean_object* v_head_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_3938_; 
v_head_3925_ = lean_ctor_get(v___x_3919_, 0);
v_isSharedCheck_3938_ = !lean_is_exclusive(v___x_3919_);
if (v_isSharedCheck_3938_ == 0)
{
lean_object* v_unused_3939_; 
v_unused_3939_ = lean_ctor_get(v___x_3919_, 1);
lean_dec(v_unused_3939_);
v___x_3927_ = v___x_3919_;
v_isShared_3928_ = v_isSharedCheck_3938_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_head_3925_);
lean_dec(v___x_3919_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_3938_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3932_; 
v___x_3929_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__23, &l_Lean_Linter_checkDeprecated___closed__23_once, _init_l_Lean_Linter_checkDeprecated___closed__23);
v___x_3930_ = l_Lean_MessageData_ofName(v_head_3925_);
if (v_isShared_3924_ == 0)
{
lean_ctor_set_tag(v___x_3923_, 7);
lean_ctor_set(v___x_3923_, 1, v___x_3930_);
lean_ctor_set(v___x_3923_, 0, v___x_3929_);
v___x_3932_ = v___x_3923_;
goto v_reusejp_3931_;
}
else
{
lean_object* v_reuseFailAlloc_3937_; 
v_reuseFailAlloc_3937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3937_, 0, v___x_3929_);
lean_ctor_set(v_reuseFailAlloc_3937_, 1, v___x_3930_);
v___x_3932_ = v_reuseFailAlloc_3937_;
goto v_reusejp_3931_;
}
v_reusejp_3931_:
{
lean_object* v___x_3933_; lean_object* v___x_3935_; 
v___x_3933_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__25, &l_Lean_Linter_checkDeprecated___closed__25_once, _init_l_Lean_Linter_checkDeprecated___closed__25);
if (v_isShared_3928_ == 0)
{
lean_ctor_set_tag(v___x_3927_, 7);
lean_ctor_set(v___x_3927_, 1, v___x_3933_);
lean_ctor_set(v___x_3927_, 0, v___x_3932_);
v___x_3935_ = v___x_3927_;
goto v_reusejp_3934_;
}
else
{
lean_object* v_reuseFailAlloc_3936_; 
v_reuseFailAlloc_3936_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3936_, 0, v___x_3932_);
lean_ctor_set(v_reuseFailAlloc_3936_, 1, v___x_3933_);
v___x_3935_ = v_reuseFailAlloc_3936_;
goto v_reusejp_3934_;
}
v_reusejp_3934_:
{
v___y_3854_ = v_msg_3894_;
v___y_3855_ = v___y_3898_;
v___y_3856_ = v___y_3896_;
v___y_3857_ = v___y_3895_;
v___y_3858_ = v___y_3897_;
v___y_3859_ = v___x_3935_;
goto v___jp_3853_;
}
}
}
}
else
{
lean_del_object(v___x_3923_);
lean_dec(v_tail_3921_);
lean_dec_ref_known(v___x_3919_, 2);
v___y_3874_ = v_msg_3894_;
v___y_3875_ = v___y_3898_;
v___y_3876_ = v___y_3895_;
v___y_3877_ = v___y_3896_;
v___y_3878_ = v___y_3897_;
goto v___jp_3873_;
}
}
}
else
{
lean_dec_ref_known(v___x_3919_, 2);
lean_dec(v_tail_3920_);
v___y_3874_ = v_msg_3894_;
v___y_3875_ = v___y_3898_;
v___y_3876_ = v___y_3895_;
v___y_3877_ = v___y_3896_;
v___y_3878_ = v___y_3897_;
goto v___jp_3873_;
}
}
else
{
lean_dec(v___x_3919_);
v___y_3874_ = v_msg_3894_;
v___y_3875_ = v___y_3898_;
v___y_3876_ = v___y_3895_;
v___y_3877_ = v___y_3896_;
v___y_3878_ = v___y_3897_;
goto v___jp_3873_;
}
}
}
else
{
lean_dec(v___x_3820_);
lean_dec_ref(v_env_3813_);
lean_dec_ref(v___x_3808_);
v_msg_3824_ = v_msg_3894_;
v___y_3825_ = v___y_3895_;
v___y_3826_ = v___y_3896_;
v___y_3827_ = v___y_3897_;
v___y_3828_ = v___y_3898_;
goto v___jp_3823_;
}
}
}
else
{
lean_dec(v___x_3820_);
lean_dec(v___x_3819_);
lean_dec_ref(v_env_3813_);
lean_dec_ref(v___x_3808_);
v_msg_3824_ = v_msg_3894_;
v___y_3825_ = v___y_3895_;
v___y_3826_ = v___y_3896_;
v___y_3827_ = v___y_3897_;
v___y_3828_ = v___y_3898_;
goto v___jp_3823_;
}
}
}
else
{
lean_object* v_a_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3961_; 
lean_dec(v___x_3820_);
lean_dec(v___x_3819_);
lean_dec(v_val_3818_);
lean_dec(v_val_3816_);
lean_dec_ref(v_env_3813_);
lean_dec_ref_known(v___x_3811_, 2);
lean_dec_ref(v___x_3808_);
lean_dec(v_val_3806_);
lean_dec(v_hint_3764_);
lean_dec(v_declName_3763_);
v_a_3954_ = lean_ctor_get(v___x_3821_, 0);
v_isSharedCheck_3961_ = !lean_is_exclusive(v___x_3821_);
if (v_isSharedCheck_3961_ == 0)
{
v___x_3956_ = v___x_3821_;
v_isShared_3957_ = v_isSharedCheck_3961_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_a_3954_);
lean_dec(v___x_3821_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3961_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v___x_3959_; 
if (v_isShared_3957_ == 0)
{
v___x_3959_ = v___x_3956_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v_a_3954_);
v___x_3959_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
return v___x_3959_;
}
}
}
}
else
{
lean_dec(v___x_3817_);
lean_dec(v_val_3816_);
lean_dec_ref(v_env_3813_);
lean_dec_ref(v___x_3808_);
lean_dec(v_val_3806_);
lean_dec(v_hint_3764_);
v_extraMsg_3779_ = v___x_3811_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
v___y_3782_ = v_a_3767_;
v___y_3783_ = v_a_3768_;
goto v___jp_3778_;
}
}
else
{
lean_dec(v___x_3815_);
lean_dec_ref(v_env_3813_);
lean_dec_ref(v___x_3808_);
lean_dec(v_val_3806_);
lean_dec(v_hint_3764_);
v_extraMsg_3779_ = v___x_3811_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
v___y_3782_ = v_a_3767_;
v___y_3783_ = v_a_3768_;
goto v___jp_3778_;
}
}
}
else
{
lean_object* v_val_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; 
lean_inc_ref(v_text_x3f_3803_);
lean_dec(v_val_3802_);
lean_dec(v_hint_3764_);
v_val_3962_ = lean_ctor_get(v_text_x3f_3803_, 0);
lean_inc(v_val_3962_);
lean_dec_ref_known(v_text_x3f_3803_, 1);
v___x_3963_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__27, &l_Lean_Linter_checkDeprecated___closed__27_once, _init_l_Lean_Linter_checkDeprecated___closed__27);
v___x_3964_ = l_Lean_stringToMessageData(v_val_3962_);
v___x_3965_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3963_);
lean_ctor_set(v___x_3965_, 1, v___x_3964_);
v_extraMsg_3779_ = v___x_3965_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
v___y_3782_ = v_a_3767_;
v___y_3783_ = v_a_3768_;
goto v___jp_3778_;
}
}
else
{
lean_object* v___x_3966_; lean_object* v___x_3968_; 
lean_dec(v___x_3801_);
lean_dec(v_hint_3764_);
lean_dec(v_declName_3763_);
v___x_3966_ = lean_box(0);
if (v_isShared_3775_ == 0)
{
lean_ctor_set(v___x_3774_, 0, v___x_3966_);
v___x_3968_ = v___x_3774_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v___x_3966_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
}
v___jp_3778_:
{
lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; 
v___x_3784_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3785_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3786_ = l_Lean_MessageData_ofConstName(v_declName_3763_, v___x_3777_);
v___x_3787_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3785_);
lean_ctor_set(v___x_3787_, 1, v___x_3786_);
v___x_3788_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__1, &l_Lean_Linter_checkDeprecated___closed__1_once, _init_l_Lean_Linter_checkDeprecated___closed__1);
v___x_3789_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3787_);
lean_ctor_set(v___x_3789_, 1, v___x_3788_);
v___x_3790_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3790_, 0, v___x_3789_);
lean_ctor_set(v___x_3790_, 1, v_extraMsg_3779_);
v___x_3791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3784_);
lean_ctor_set(v___x_3791_, 1, v___x_3790_);
v___x_3792_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_3791_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_);
return v___x_3792_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object* v_declName_3971_, lean_object* v_hint_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l_Lean_Linter_checkDeprecated(v_declName_3971_, v_hint_3972_, v_a_3973_, v_a_3974_, v_a_3975_, v_a_3976_);
lean_dec(v_a_3976_);
lean_dec_ref(v_a_3975_);
lean_dec(v_a_3974_);
lean_dec_ref(v_a_3973_);
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object* v_o_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_){
_start:
{
lean_object* v___x_3985_; 
v___x_3985_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3979_, v___y_3983_);
return v___x_3985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object* v_o_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_){
_start:
{
lean_object* v_res_3992_; 
v_res_3992_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(v_o_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_);
lean_dec(v___y_3990_);
lean_dec_ref(v___y_3989_);
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object* v_inst_3993_, lean_object* v_R_3994_, lean_object* v_a_3995_, lean_object* v_b_3996_){
_start:
{
lean_object* v___x_3997_; 
v___x_3997_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v_a_3995_, v_b_3996_);
return v___x_3997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt(lean_object* v_ref_3998_, lean_object* v_declName_3999_, lean_object* v_hint_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_){
_start:
{
lean_object* v_toCold_4006_; lean_object* v_currRecDepth_4007_; lean_object* v_ref_4008_; uint16_t v_optionFlags_4009_; uint8_t v_suppressElabErrors_4010_; uint8_t v_checkDeprecated_4011_; uint8_t v_isRecordingDeps_4012_; lean_object* v_ref_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; 
v_toCold_4006_ = lean_ctor_get(v_a_4003_, 0);
v_currRecDepth_4007_ = lean_ctor_get(v_a_4003_, 1);
v_ref_4008_ = lean_ctor_get(v_a_4003_, 2);
v_optionFlags_4009_ = lean_ctor_get_uint16(v_a_4003_, sizeof(void*)*3);
v_suppressElabErrors_4010_ = lean_ctor_get_uint8(v_a_4003_, sizeof(void*)*3 + 2);
v_checkDeprecated_4011_ = lean_ctor_get_uint8(v_a_4003_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4012_ = lean_ctor_get_uint8(v_a_4003_, sizeof(void*)*3 + 4);
v_ref_4013_ = l_Lean_replaceRef(v_ref_3998_, v_ref_4008_);
lean_inc(v_currRecDepth_4007_);
lean_inc_ref(v_toCold_4006_);
v___x_4014_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4014_, 0, v_toCold_4006_);
lean_ctor_set(v___x_4014_, 1, v_currRecDepth_4007_);
lean_ctor_set(v___x_4014_, 2, v_ref_4013_);
lean_ctor_set_uint16(v___x_4014_, sizeof(void*)*3, v_optionFlags_4009_);
lean_ctor_set_uint8(v___x_4014_, sizeof(void*)*3 + 2, v_suppressElabErrors_4010_);
lean_ctor_set_uint8(v___x_4014_, sizeof(void*)*3 + 3, v_checkDeprecated_4011_);
lean_ctor_set_uint8(v___x_4014_, sizeof(void*)*3 + 4, v_isRecordingDeps_4012_);
v___x_4015_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_ref_3998_, v___x_4014_);
if (lean_obj_tag(v___x_4015_) == 0)
{
lean_object* v_a_4016_; lean_object* v___x_4018_; uint8_t v_isShared_4019_; uint8_t v_isSharedCheck_4026_; 
v_a_4016_ = lean_ctor_get(v___x_4015_, 0);
v_isSharedCheck_4026_ = !lean_is_exclusive(v___x_4015_);
if (v_isSharedCheck_4026_ == 0)
{
v___x_4018_ = v___x_4015_;
v_isShared_4019_ = v_isSharedCheck_4026_;
goto v_resetjp_4017_;
}
else
{
lean_inc(v_a_4016_);
lean_dec(v___x_4015_);
v___x_4018_ = lean_box(0);
v_isShared_4019_ = v_isSharedCheck_4026_;
goto v_resetjp_4017_;
}
v_resetjp_4017_:
{
uint8_t v___x_4020_; 
v___x_4020_ = lean_unbox(v_a_4016_);
lean_dec(v_a_4016_);
if (v___x_4020_ == 0)
{
lean_object* v___x_4021_; lean_object* v___x_4023_; 
lean_dec_ref_known(v___x_4014_, 3);
lean_dec(v_hint_4000_);
lean_dec(v_declName_3999_);
v___x_4021_ = lean_box(0);
if (v_isShared_4019_ == 0)
{
lean_ctor_set(v___x_4018_, 0, v___x_4021_);
v___x_4023_ = v___x_4018_;
goto v_reusejp_4022_;
}
else
{
lean_object* v_reuseFailAlloc_4024_; 
v_reuseFailAlloc_4024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4024_, 0, v___x_4021_);
v___x_4023_ = v_reuseFailAlloc_4024_;
goto v_reusejp_4022_;
}
v_reusejp_4022_:
{
return v___x_4023_;
}
}
else
{
lean_object* v___x_4025_; 
lean_del_object(v___x_4018_);
v___x_4025_ = l_Lean_Linter_checkDeprecated(v_declName_3999_, v_hint_4000_, v_a_4001_, v_a_4002_, v___x_4014_, v_a_4004_);
lean_dec_ref_known(v___x_4014_, 3);
return v___x_4025_;
}
}
}
else
{
lean_object* v_a_4027_; lean_object* v___x_4029_; uint8_t v_isShared_4030_; uint8_t v_isSharedCheck_4034_; 
lean_dec_ref_known(v___x_4014_, 3);
lean_dec(v_hint_4000_);
lean_dec(v_declName_3999_);
v_a_4027_ = lean_ctor_get(v___x_4015_, 0);
v_isSharedCheck_4034_ = !lean_is_exclusive(v___x_4015_);
if (v_isSharedCheck_4034_ == 0)
{
v___x_4029_ = v___x_4015_;
v_isShared_4030_ = v_isSharedCheck_4034_;
goto v_resetjp_4028_;
}
else
{
lean_inc(v_a_4027_);
lean_dec(v___x_4015_);
v___x_4029_ = lean_box(0);
v_isShared_4030_ = v_isSharedCheck_4034_;
goto v_resetjp_4028_;
}
v_resetjp_4028_:
{
lean_object* v___x_4032_; 
if (v_isShared_4030_ == 0)
{
v___x_4032_ = v___x_4029_;
goto v_reusejp_4031_;
}
else
{
lean_object* v_reuseFailAlloc_4033_; 
v_reuseFailAlloc_4033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4033_, 0, v_a_4027_);
v___x_4032_ = v_reuseFailAlloc_4033_;
goto v_reusejp_4031_;
}
v_reusejp_4031_:
{
return v___x_4032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object* v_ref_4035_, lean_object* v_declName_4036_, lean_object* v_hint_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_){
_start:
{
lean_object* v_res_4043_; 
v_res_4043_ = l_Lean_Linter_checkDeprecatedAt(v_ref_4035_, v_declName_4036_, v_hint_4037_, v_a_4038_, v_a_4039_, v_a_4040_, v_a_4041_);
lean_dec(v_a_4041_);
lean_dec_ref(v_a_4040_);
lean_dec(v_a_4039_);
lean_dec_ref(v_a_4038_);
lean_dec(v_ref_4035_);
return v_res_4043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t v_sz_4044_, size_t v_i_4045_, lean_object* v_bs_4046_){
_start:
{
uint8_t v___x_4047_; 
v___x_4047_ = lean_usize_dec_lt(v_i_4045_, v_sz_4044_);
if (v___x_4047_ == 0)
{
lean_object* v___x_4048_; 
v___x_4048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4048_, 0, v_bs_4046_);
return v___x_4048_;
}
else
{
lean_object* v_v_4049_; lean_object* v___x_4050_; 
v_v_4049_ = lean_array_uget_borrowed(v_bs_4046_, v_i_4045_);
v___x_4050_ = l_Lean_Syntax_getRange_x3f(v_v_4049_, v___x_4047_);
if (lean_obj_tag(v___x_4050_) == 0)
{
lean_object* v___x_4051_; 
lean_dec_ref(v_bs_4046_);
v___x_4051_ = lean_box(0);
return v___x_4051_;
}
else
{
lean_object* v_val_4052_; lean_object* v___x_4053_; lean_object* v_bs_x27_4054_; size_t v___x_4055_; size_t v___x_4056_; lean_object* v___x_4057_; 
v_val_4052_ = lean_ctor_get(v___x_4050_, 0);
lean_inc(v_val_4052_);
lean_dec_ref_known(v___x_4050_, 1);
v___x_4053_ = lean_unsigned_to_nat(0u);
v_bs_x27_4054_ = lean_array_uset(v_bs_4046_, v_i_4045_, v___x_4053_);
v___x_4055_ = ((size_t)1ULL);
v___x_4056_ = lean_usize_add(v_i_4045_, v___x_4055_);
v___x_4057_ = lean_array_uset(v_bs_x27_4054_, v_i_4045_, v_val_4052_);
v_i_4045_ = v___x_4056_;
v_bs_4046_ = v___x_4057_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object* v_sz_4059_, lean_object* v_i_4060_, lean_object* v_bs_4061_){
_start:
{
size_t v_sz_boxed_4062_; size_t v_i_boxed_4063_; lean_object* v_res_4064_; 
v_sz_boxed_4062_ = lean_unbox_usize(v_sz_4059_);
lean_dec(v_sz_4059_);
v_i_boxed_4063_ = lean_unbox_usize(v_i_4060_);
lean_dec(v_i_4060_);
v_res_4064_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_boxed_4062_, v_i_boxed_4063_, v_bs_4061_);
return v_res_4064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object* v_whole_4070_, lean_object* v_elems_4071_, lean_object* v_i_4072_, lean_object* v_a_4073_){
_start:
{
lean_object* v_toCold_4078_; lean_object* v_fileMap_4079_; lean_object* v_source_4080_; uint8_t v___x_4081_; lean_object* v___x_4082_; 
v_toCold_4078_ = lean_ctor_get(v_a_4073_, 0);
v_fileMap_4079_ = lean_ctor_get(v_toCold_4078_, 1);
v_source_4080_ = lean_ctor_get(v_fileMap_4079_, 0);
v___x_4081_ = 1;
v___x_4082_ = l_Lean_Syntax_getSubstring_x3f(v_whole_4070_, v___x_4081_, v___x_4081_);
if (lean_obj_tag(v___x_4082_) == 0)
{
lean_dec_ref(v_elems_4071_);
lean_dec(v_whole_4070_);
goto v___jp_4075_;
}
else
{
lean_object* v_val_4083_; lean_object* v___x_4085_; uint8_t v_isShared_4086_; uint8_t v_isSharedCheck_4153_; 
v_val_4083_ = lean_ctor_get(v___x_4082_, 0);
v_isSharedCheck_4153_ = !lean_is_exclusive(v___x_4082_);
if (v_isSharedCheck_4153_ == 0)
{
v___x_4085_ = v___x_4082_;
v_isShared_4086_ = v_isSharedCheck_4153_;
goto v_resetjp_4084_;
}
else
{
lean_inc(v_val_4083_);
lean_dec(v___x_4082_);
v___x_4085_ = lean_box(0);
v_isShared_4086_ = v_isSharedCheck_4153_;
goto v_resetjp_4084_;
}
v_resetjp_4084_:
{
lean_object* v_str_4087_; uint8_t v___x_4088_; 
v_str_4087_ = lean_ctor_get(v_val_4083_, 0);
lean_inc_ref(v_str_4087_);
lean_dec(v_val_4083_);
v___x_4088_ = lean_string_dec_eq(v_str_4087_, v_source_4080_);
lean_dec_ref(v_str_4087_);
if (v___x_4088_ == 0)
{
lean_del_object(v___x_4085_);
lean_dec_ref(v_elems_4071_);
lean_dec(v_whole_4070_);
goto v___jp_4075_;
}
else
{
lean_object* v___x_4089_; 
v___x_4089_ = l_Lean_Syntax_getRange_x3f(v_whole_4070_, v___x_4081_);
if (lean_obj_tag(v___x_4089_) == 1)
{
lean_object* v_val_4090_; lean_object* v___x_4092_; uint8_t v_isShared_4093_; uint8_t v_isSharedCheck_4150_; 
v_val_4090_ = lean_ctor_get(v___x_4089_, 0);
v_isSharedCheck_4150_ = !lean_is_exclusive(v___x_4089_);
if (v_isSharedCheck_4150_ == 0)
{
v___x_4092_ = v___x_4089_;
v_isShared_4093_ = v_isSharedCheck_4150_;
goto v_resetjp_4091_;
}
else
{
lean_inc(v_val_4090_);
lean_dec(v___x_4089_);
v___x_4092_ = lean_box(0);
v_isShared_4093_ = v_isSharedCheck_4150_;
goto v_resetjp_4091_;
}
v_resetjp_4091_:
{
lean_object* v_fst_4095_; lean_object* v_snd_4096_; size_t v_sz_4114_; size_t v___x_4115_; lean_object* v___x_4116_; 
v_sz_4114_ = lean_array_size(v_elems_4071_);
v___x_4115_ = ((size_t)0ULL);
v___x_4116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_4114_, v___x_4115_, v_elems_4071_);
if (lean_obj_tag(v___x_4116_) == 1)
{
lean_object* v_val_4117_; lean_object* v___x_4119_; uint8_t v_isShared_4120_; uint8_t v_isSharedCheck_4147_; 
v_val_4117_ = lean_ctor_get(v___x_4116_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___x_4116_);
if (v_isSharedCheck_4147_ == 0)
{
v___x_4119_ = v___x_4116_;
v_isShared_4120_ = v_isSharedCheck_4147_;
goto v_resetjp_4118_;
}
else
{
lean_inc(v_val_4117_);
lean_dec(v___x_4116_);
v___x_4119_ = lean_box(0);
v_isShared_4120_ = v_isSharedCheck_4147_;
goto v_resetjp_4118_;
}
v_resetjp_4118_:
{
lean_object* v___x_4121_; uint8_t v___x_4122_; 
v___x_4121_ = lean_array_get_size(v_val_4117_);
v___x_4122_ = lean_nat_dec_lt(v_i_4072_, v___x_4121_);
if (v___x_4122_ == 0)
{
lean_object* v___x_4123_; lean_object* v___x_4124_; 
lean_del_object(v___x_4119_);
lean_dec(v_val_4117_);
lean_del_object(v___x_4092_);
lean_dec(v_val_4090_);
lean_del_object(v___x_4085_);
lean_dec(v_whole_4070_);
v___x_4123_ = lean_box(0);
v___x_4124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4124_, 0, v___x_4123_);
return v___x_4124_;
}
else
{
lean_object* v___x_4125_; uint8_t v___x_4126_; 
v___x_4125_ = lean_unsigned_to_nat(1u);
v___x_4126_ = lean_nat_dec_eq(v___x_4121_, v___x_4125_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; lean_object* v___x_4128_; uint8_t v___x_4129_; 
lean_del_object(v___x_4119_);
v___x_4127_ = lean_array_fget_borrowed(v_val_4117_, v_i_4072_);
v___x_4128_ = lean_nat_add(v_i_4072_, v___x_4125_);
v___x_4129_ = lean_nat_dec_lt(v___x_4128_, v___x_4121_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v_stop_4133_; lean_object* v_stop_4134_; 
lean_inc(v___x_4127_);
lean_dec(v___x_4128_);
v___x_4130_ = l_Lean_Syntax_instInhabitedRange_default;
v___x_4131_ = lean_nat_sub(v_i_4072_, v___x_4125_);
v___x_4132_ = lean_array_get(v___x_4130_, v_val_4117_, v___x_4131_);
lean_dec(v___x_4131_);
lean_dec(v_val_4117_);
v_stop_4133_ = lean_ctor_get(v___x_4132_, 1);
lean_inc(v_stop_4133_);
lean_dec(v___x_4132_);
v_stop_4134_ = lean_ctor_get(v___x_4127_, 1);
lean_inc(v_stop_4134_);
lean_dec(v___x_4127_);
v_fst_4095_ = v_stop_4133_;
v_snd_4096_ = v_stop_4134_;
goto v___jp_4094_;
}
else
{
lean_object* v_start_4135_; lean_object* v___x_4136_; lean_object* v_start_4137_; 
v_start_4135_ = lean_ctor_get(v___x_4127_, 0);
lean_inc(v_start_4135_);
v___x_4136_ = lean_array_fget(v_val_4117_, v___x_4128_);
lean_dec(v___x_4128_);
lean_dec(v_val_4117_);
v_start_4137_ = lean_ctor_get(v___x_4136_, 0);
lean_inc(v_start_4137_);
lean_dec(v___x_4136_);
v_fst_4095_ = v_start_4135_;
v_snd_4096_ = v_start_4137_;
goto v___jp_4094_;
}
}
else
{
lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4141_; 
lean_dec(v_val_4117_);
lean_del_object(v___x_4092_);
lean_dec(v_val_4090_);
lean_del_object(v___x_4085_);
v___x_4138_ = lean_box(0);
v___x_4139_ = ((lean_object*)(l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1));
if (v_isShared_4120_ == 0)
{
lean_ctor_set(v___x_4119_, 0, v_whole_4070_);
v___x_4141_ = v___x_4119_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_whole_4070_);
v___x_4141_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
uint8_t v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; 
v___x_4142_ = 0;
v___x_4143_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4143_, 0, v___x_4139_);
lean_ctor_set(v___x_4143_, 1, v___x_4141_);
lean_ctor_set(v___x_4143_, 2, v___x_4138_);
lean_ctor_set_uint8(v___x_4143_, sizeof(void*)*3, v___x_4142_);
v___x_4144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4144_, 0, v___x_4143_);
v___x_4145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4145_, 0, v___x_4144_);
return v___x_4145_;
}
}
}
}
}
else
{
lean_object* v___x_4148_; lean_object* v___x_4149_; 
lean_dec(v___x_4116_);
lean_del_object(v___x_4092_);
lean_dec(v_val_4090_);
lean_del_object(v___x_4085_);
lean_dec(v_whole_4070_);
v___x_4148_ = lean_box(0);
v___x_4149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4149_, 0, v___x_4148_);
return v___x_4149_;
}
v___jp_4094_:
{
lean_object* v_start_4097_; lean_object* v_stop_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4106_; 
v_start_4097_ = lean_ctor_get(v_val_4090_, 0);
lean_inc(v_start_4097_);
v_stop_4098_ = lean_ctor_get(v_val_4090_, 1);
lean_inc(v_stop_4098_);
lean_dec(v_val_4090_);
v___x_4099_ = lean_string_utf8_extract(v_source_4080_, v_start_4097_, v_fst_4095_);
lean_dec(v_fst_4095_);
lean_dec(v_start_4097_);
v___x_4100_ = lean_string_utf8_extract(v_source_4080_, v_snd_4096_, v_stop_4098_);
lean_dec(v_stop_4098_);
lean_dec(v_snd_4096_);
v___x_4101_ = lean_string_append(v___x_4099_, v___x_4100_);
lean_dec_ref(v___x_4100_);
v___x_4102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4102_, 0, v___x_4101_);
v___x_4103_ = lean_box(0);
v___x_4104_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4104_, 0, v___x_4102_);
lean_ctor_set(v___x_4104_, 1, v___x_4103_);
lean_ctor_set(v___x_4104_, 2, v___x_4103_);
lean_ctor_set(v___x_4104_, 3, v___x_4103_);
lean_ctor_set(v___x_4104_, 4, v___x_4103_);
lean_ctor_set(v___x_4104_, 5, v___x_4103_);
if (v_isShared_4093_ == 0)
{
lean_ctor_set(v___x_4092_, 0, v_whole_4070_);
v___x_4106_ = v___x_4092_;
goto v_reusejp_4105_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v_whole_4070_);
v___x_4106_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4105_;
}
v_reusejp_4105_:
{
uint8_t v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4110_; 
v___x_4107_ = 0;
v___x_4108_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4108_, 0, v___x_4104_);
lean_ctor_set(v___x_4108_, 1, v___x_4106_);
lean_ctor_set(v___x_4108_, 2, v___x_4103_);
lean_ctor_set_uint8(v___x_4108_, sizeof(void*)*3, v___x_4107_);
if (v_isShared_4086_ == 0)
{
lean_ctor_set(v___x_4085_, 0, v___x_4108_);
v___x_4110_ = v___x_4085_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v___x_4108_);
v___x_4110_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
lean_object* v___x_4111_; 
v___x_4111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4111_, 0, v___x_4110_);
return v___x_4111_;
}
}
}
}
}
else
{
lean_object* v___x_4151_; lean_object* v___x_4152_; 
lean_dec(v___x_4089_);
lean_del_object(v___x_4085_);
lean_dec_ref(v_elems_4071_);
lean_dec(v_whole_4070_);
v___x_4151_ = lean_box(0);
v___x_4152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4151_);
return v___x_4152_;
}
}
}
}
v___jp_4075_:
{
lean_object* v___x_4076_; lean_object* v___x_4077_; 
v___x_4076_ = lean_box(0);
v___x_4077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4077_, 0, v___x_4076_);
return v___x_4077_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object* v_whole_4154_, lean_object* v_elems_4155_, lean_object* v_i_4156_, lean_object* v_a_4157_, lean_object* v_a_4158_){
_start:
{
lean_object* v_res_4159_; 
v_res_4159_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4154_, v_elems_4155_, v_i_4156_, v_a_4157_);
lean_dec_ref(v_a_4157_);
lean_dec(v_i_4156_);
return v_res_4159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion(lean_object* v_whole_4160_, lean_object* v_elems_4161_, lean_object* v_i_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_){
_start:
{
lean_object* v___x_4166_; 
v___x_4166_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4160_, v_elems_4161_, v_i_4162_, v_a_4163_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___boxed(lean_object* v_whole_4167_, lean_object* v_elems_4168_, lean_object* v_i_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_){
_start:
{
lean_object* v_res_4173_; 
v_res_4173_ = l_Lean_Linter_mkListRemovalSuggestion(v_whole_4167_, v_elems_4168_, v_i_4169_, v_a_4170_, v_a_4171_);
lean_dec(v_a_4171_);
lean_dec_ref(v_a_4170_);
lean_dec(v_i_4169_);
return v_res_4173_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(lean_object* v_declName_4174_, lean_object* v_as_4175_, size_t v_i_4176_, size_t v_stop_4177_){
_start:
{
uint8_t v___x_4178_; 
v___x_4178_ = lean_usize_dec_eq(v_i_4176_, v_stop_4177_);
if (v___x_4178_ == 0)
{
lean_object* v___x_4179_; lean_object* v_projFn_4180_; uint8_t v___x_4181_; 
v___x_4179_ = lean_array_uget_borrowed(v_as_4175_, v_i_4176_);
v_projFn_4180_ = lean_ctor_get(v___x_4179_, 1);
v___x_4181_ = lean_name_eq(v_projFn_4180_, v_declName_4174_);
if (v___x_4181_ == 0)
{
size_t v___x_4182_; size_t v___x_4183_; 
v___x_4182_ = ((size_t)1ULL);
v___x_4183_ = lean_usize_add(v_i_4176_, v___x_4182_);
v_i_4176_ = v___x_4183_;
goto _start;
}
else
{
return v___x_4181_;
}
}
else
{
uint8_t v___x_4185_; 
v___x_4185_ = 0;
return v___x_4185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0___boxed(lean_object* v_declName_4186_, lean_object* v_as_4187_, lean_object* v_i_4188_, lean_object* v_stop_4189_){
_start:
{
size_t v_i_boxed_4190_; size_t v_stop_boxed_4191_; uint8_t v_res_4192_; lean_object* v_r_4193_; 
v_i_boxed_4190_ = lean_unbox_usize(v_i_4188_);
lean_dec(v_i_4188_);
v_stop_boxed_4191_ = lean_unbox_usize(v_stop_4189_);
lean_dec(v_stop_4189_);
v_res_4192_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4186_, v_as_4187_, v_i_boxed_4190_, v_stop_boxed_4191_);
lean_dec_ref(v_as_4187_);
lean_dec(v_declName_4186_);
v_r_4193_ = lean_box(v_res_4192_);
return v_r_4193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(lean_object* v_env_4194_, lean_object* v_declName_4195_){
_start:
{
lean_object* v___y_4219_; lean_object* v___x_4236_; 
lean_inc(v_declName_4195_);
v___x_4236_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_4194_, v_declName_4195_);
if (lean_obj_tag(v___x_4236_) == 0)
{
lean_inc(v_declName_4195_);
v___y_4219_ = v_declName_4195_;
goto v___jp_4218_;
}
else
{
lean_object* v_val_4237_; lean_object* v_ctorName_4238_; 
v_val_4237_ = lean_ctor_get(v___x_4236_, 0);
lean_inc(v_val_4237_);
lean_dec_ref_known(v___x_4236_, 1);
v_ctorName_4238_ = lean_ctor_get(v_val_4237_, 0);
lean_inc(v_ctorName_4238_);
lean_dec(v_val_4237_);
v___y_4219_ = v_ctorName_4238_;
goto v___jp_4218_;
}
v___jp_4196_:
{
lean_object* v_structName_4197_; lean_object* v___x_4198_; 
v_structName_4197_ = l_Lean_Name_getPrefix(v_declName_4195_);
lean_inc(v_structName_4197_);
v___x_4198_ = l_Lean_getStructureInfo_x3f(v_env_4194_, v_structName_4197_);
if (lean_obj_tag(v___x_4198_) == 0)
{
lean_object* v___x_4199_; 
lean_dec(v_structName_4197_);
lean_dec(v_declName_4195_);
v___x_4199_ = lean_box(0);
return v___x_4199_;
}
else
{
lean_object* v_val_4200_; lean_object* v___x_4202_; uint8_t v_isShared_4203_; uint8_t v_isSharedCheck_4217_; 
v_val_4200_ = lean_ctor_get(v___x_4198_, 0);
v_isSharedCheck_4217_ = !lean_is_exclusive(v___x_4198_);
if (v_isSharedCheck_4217_ == 0)
{
v___x_4202_ = v___x_4198_;
v_isShared_4203_ = v_isSharedCheck_4217_;
goto v_resetjp_4201_;
}
else
{
lean_inc(v_val_4200_);
lean_dec(v___x_4198_);
v___x_4202_ = lean_box(0);
v_isShared_4203_ = v_isSharedCheck_4217_;
goto v_resetjp_4201_;
}
v_resetjp_4201_:
{
lean_object* v_parentInfo_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; uint8_t v___x_4207_; 
v_parentInfo_4204_ = lean_ctor_get(v_val_4200_, 3);
lean_inc_ref(v_parentInfo_4204_);
lean_dec(v_val_4200_);
v___x_4205_ = lean_unsigned_to_nat(0u);
v___x_4206_ = lean_array_get_size(v_parentInfo_4204_);
v___x_4207_ = lean_nat_dec_lt(v___x_4205_, v___x_4206_);
if (v___x_4207_ == 0)
{
lean_object* v___x_4208_; 
lean_dec_ref(v_parentInfo_4204_);
lean_del_object(v___x_4202_);
lean_dec(v_structName_4197_);
lean_dec(v_declName_4195_);
v___x_4208_ = lean_box(0);
return v___x_4208_;
}
else
{
if (v___x_4207_ == 0)
{
lean_object* v___x_4209_; 
lean_dec_ref(v_parentInfo_4204_);
lean_del_object(v___x_4202_);
lean_dec(v_structName_4197_);
lean_dec(v_declName_4195_);
v___x_4209_ = lean_box(0);
return v___x_4209_;
}
else
{
size_t v___x_4210_; size_t v___x_4211_; uint8_t v___x_4212_; 
v___x_4210_ = ((size_t)0ULL);
v___x_4211_ = lean_usize_of_nat(v___x_4206_);
v___x_4212_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4195_, v_parentInfo_4204_, v___x_4210_, v___x_4211_);
lean_dec_ref(v_parentInfo_4204_);
lean_dec(v_declName_4195_);
if (v___x_4212_ == 0)
{
lean_object* v___x_4213_; 
lean_del_object(v___x_4202_);
lean_dec(v_structName_4197_);
v___x_4213_ = lean_box(0);
return v___x_4213_;
}
else
{
lean_object* v___x_4215_; 
if (v_isShared_4203_ == 0)
{
lean_ctor_set(v___x_4202_, 0, v_structName_4197_);
v___x_4215_ = v___x_4202_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4216_, 0, v_structName_4197_);
v___x_4215_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
return v___x_4215_;
}
}
}
}
}
}
}
v___jp_4218_:
{
uint8_t v___x_4220_; lean_object* v___x_4221_; 
v___x_4220_ = 0;
v___x_4221_ = l_Lean_Environment_findAsync_x3f(v_env_4194_, v___y_4219_, v___x_4220_);
lean_dec(v___y_4219_);
if (lean_obj_tag(v___x_4221_) == 1)
{
lean_object* v_val_4222_; lean_object* v___x_4224_; uint8_t v_isShared_4225_; uint8_t v_isSharedCheck_4235_; 
v_val_4222_ = lean_ctor_get(v___x_4221_, 0);
v_isSharedCheck_4235_ = !lean_is_exclusive(v___x_4221_);
if (v_isSharedCheck_4235_ == 0)
{
v___x_4224_ = v___x_4221_;
v_isShared_4225_ = v_isSharedCheck_4235_;
goto v_resetjp_4223_;
}
else
{
lean_inc(v_val_4222_);
lean_dec(v___x_4221_);
v___x_4224_ = lean_box(0);
v_isShared_4225_ = v_isSharedCheck_4235_;
goto v_resetjp_4223_;
}
v_resetjp_4223_:
{
uint8_t v_kind_4226_; uint8_t v___x_4227_; uint8_t v___x_4228_; 
v_kind_4226_ = lean_ctor_get_uint8(v_val_4222_, sizeof(void*)*3);
v___x_4227_ = 6;
v___x_4228_ = l_Lean_instBEqConstantKind_beq(v_kind_4226_, v___x_4227_);
if (v___x_4228_ == 0)
{
lean_del_object(v___x_4224_);
lean_dec(v_val_4222_);
goto v___jp_4196_;
}
else
{
lean_object* v___x_4229_; 
v___x_4229_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_4222_);
if (lean_obj_tag(v___x_4229_) == 6)
{
lean_object* v_val_4230_; lean_object* v_induct_4231_; lean_object* v___x_4233_; 
lean_dec(v_declName_4195_);
v_val_4230_ = lean_ctor_get(v___x_4229_, 0);
lean_inc_ref(v_val_4230_);
lean_dec_ref_known(v___x_4229_, 1);
v_induct_4231_ = lean_ctor_get(v_val_4230_, 1);
lean_inc(v_induct_4231_);
lean_dec_ref(v_val_4230_);
if (v_isShared_4225_ == 0)
{
lean_ctor_set(v___x_4224_, 0, v_induct_4231_);
v___x_4233_ = v___x_4224_;
goto v_reusejp_4232_;
}
else
{
lean_object* v_reuseFailAlloc_4234_; 
v_reuseFailAlloc_4234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4234_, 0, v_induct_4231_);
v___x_4233_ = v_reuseFailAlloc_4234_;
goto v_reusejp_4232_;
}
v_reusejp_4232_:
{
return v___x_4233_;
}
}
else
{
lean_dec_ref(v___x_4229_);
lean_del_object(v___x_4224_);
goto v___jp_4196_;
}
}
}
}
else
{
lean_dec(v___x_4221_);
goto v___jp_4196_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f___boxed(lean_object* v_env_4239_, lean_object* v_declName_4240_){
_start:
{
lean_object* v_res_4241_; 
v_res_4241_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_4239_, v_declName_4240_);
lean_dec_ref(v_env_4239_);
return v_res_4241_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(lean_object* v_env_4242_, uint8_t v___x_4243_, lean_object* v_n_4244_){
_start:
{
uint8_t v___x_4245_; 
lean_inc(v_n_4244_);
v___x_4245_ = l_Lean_Linter_isDeprecated(v_env_4242_, v_n_4244_);
if (v___x_4245_ == 0)
{
lean_object* v___x_4246_; 
v___x_4246_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_4242_, v_n_4244_);
if (lean_obj_tag(v___x_4246_) == 0)
{
return v___x_4245_;
}
else
{
lean_object* v_val_4247_; uint8_t v___x_4248_; 
v_val_4247_ = lean_ctor_get(v___x_4246_, 0);
lean_inc(v_val_4247_);
lean_dec_ref_known(v___x_4246_, 1);
v___x_4248_ = l_Lean_Linter_isDeprecated(v_env_4242_, v_val_4247_);
return v___x_4248_;
}
}
else
{
lean_dec(v_n_4244_);
return v___x_4243_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed(lean_object* v_env_4249_, lean_object* v___x_4250_, lean_object* v_n_4251_){
_start:
{
uint8_t v___x_3715__boxed_4252_; uint8_t v_res_4253_; lean_object* v_r_4254_; 
v___x_3715__boxed_4252_ = lean_unbox(v___x_4250_);
v_res_4253_ = l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(v_env_4249_, v___x_3715__boxed_4252_, v_n_4251_);
lean_dec_ref(v_env_4249_);
v_r_4254_ = lean_box(v_res_4253_);
return v_r_4254_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1(void){
_start:
{
lean_object* v___x_4256_; lean_object* v___x_4257_; 
v___x_4256_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0));
v___x_4257_ = l_Lean_stringToMessageData(v___x_4256_);
return v___x_4257_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3(void){
_start:
{
lean_object* v___x_4259_; lean_object* v___x_4260_; 
v___x_4259_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2));
v___x_4260_ = l_Lean_stringToMessageData(v___x_4259_);
return v___x_4260_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5(void){
_start:
{
lean_object* v___x_4262_; lean_object* v___x_4263_; 
v___x_4262_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4));
v___x_4263_ = l_Lean_stringToMessageData(v___x_4262_);
return v___x_4263_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7(void){
_start:
{
lean_object* v___x_4265_; lean_object* v___x_4266_; 
v___x_4265_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6));
v___x_4266_ = l_Lean_stringToMessageData(v___x_4265_);
return v___x_4266_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9(void){
_start:
{
lean_object* v___x_4268_; lean_object* v___x_4269_; 
v___x_4268_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8));
v___x_4269_ = l_Lean_stringToMessageData(v___x_4268_);
return v___x_4269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object* v_ref_4270_, lean_object* v_declName_4271_, lean_object* v_attrName_4272_, lean_object* v_removal_x3f_4273_, lean_object* v_a_4274_, lean_object* v_a_4275_, lean_object* v_a_4276_, lean_object* v_a_4277_){
_start:
{
lean_object* v_toCold_4279_; lean_object* v_currRecDepth_4280_; lean_object* v_ref_4281_; uint16_t v_optionFlags_4282_; uint8_t v_suppressElabErrors_4283_; uint8_t v_checkDeprecated_4284_; uint8_t v_isRecordingDeps_4285_; lean_object* v_ref_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v_a_4289_; lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4389_; 
v_toCold_4279_ = lean_ctor_get(v_a_4276_, 0);
v_currRecDepth_4280_ = lean_ctor_get(v_a_4276_, 1);
v_ref_4281_ = lean_ctor_get(v_a_4276_, 2);
v_optionFlags_4282_ = lean_ctor_get_uint16(v_a_4276_, sizeof(void*)*3);
v_suppressElabErrors_4283_ = lean_ctor_get_uint8(v_a_4276_, sizeof(void*)*3 + 2);
v_checkDeprecated_4284_ = lean_ctor_get_uint8(v_a_4276_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4285_ = lean_ctor_get_uint8(v_a_4276_, sizeof(void*)*3 + 4);
v_ref_4286_ = l_Lean_replaceRef(v_ref_4270_, v_ref_4281_);
lean_inc(v_currRecDepth_4280_);
lean_inc_ref(v_toCold_4279_);
v___x_4287_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4287_, 0, v_toCold_4279_);
lean_ctor_set(v___x_4287_, 1, v_currRecDepth_4280_);
lean_ctor_set(v___x_4287_, 2, v_ref_4286_);
lean_ctor_set_uint16(v___x_4287_, sizeof(void*)*3, v_optionFlags_4282_);
lean_ctor_set_uint8(v___x_4287_, sizeof(void*)*3 + 2, v_suppressElabErrors_4283_);
lean_ctor_set_uint8(v___x_4287_, sizeof(void*)*3 + 3, v_checkDeprecated_4284_);
lean_ctor_set_uint8(v___x_4287_, sizeof(void*)*3 + 4, v_isRecordingDeps_4285_);
v___x_4288_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_4274_, v_a_4275_, v___x_4287_, v_a_4277_);
v_a_4289_ = lean_ctor_get(v___x_4288_, 0);
v_isSharedCheck_4389_ = !lean_is_exclusive(v___x_4288_);
if (v_isSharedCheck_4389_ == 0)
{
v___x_4291_ = v___x_4288_;
v_isShared_4292_ = v_isSharedCheck_4389_;
goto v_resetjp_4290_;
}
else
{
lean_inc(v_a_4289_);
lean_dec(v___x_4288_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4389_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4293_; uint8_t v___x_4294_; 
v___x_4293_ = l_Lean_Linter_linter_deprecated;
v___x_4294_ = l_Lean_Linter_getLinterValue(v___x_4293_, v_a_4289_);
lean_dec(v_a_4289_);
if (v___x_4294_ == 0)
{
lean_object* v___x_4295_; lean_object* v___x_4297_; 
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
lean_dec(v_ref_4270_);
v___x_4295_ = lean_box(0);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 0, v___x_4295_);
v___x_4297_ = v___x_4291_;
goto v_reusejp_4296_;
}
else
{
lean_object* v_reuseFailAlloc_4298_; 
v_reuseFailAlloc_4298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4298_, 0, v___x_4295_);
v___x_4297_ = v_reuseFailAlloc_4298_;
goto v_reusejp_4296_;
}
v_reusejp_4296_:
{
return v___x_4297_;
}
}
else
{
lean_object* v___x_4299_; lean_object* v___x_4300_; uint8_t v___x_4301_; lean_object* v_hint_4303_; lean_object* v___y_4304_; lean_object* v___y_4305_; lean_object* v___y_4306_; lean_object* v___y_4307_; uint8_t v_a_4328_; 
v___x_4299_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4287_);
v___x_4300_ = l_Lean_Linter_linter_deprecated_automationAttr;
v___x_4301_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_4299_, v___x_4300_);
lean_dec_ref(v___x_4299_);
if (v___x_4301_ == 0)
{
lean_object* v___x_4346_; lean_object* v___x_4348_; 
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
lean_dec(v_ref_4270_);
v___x_4346_ = lean_box(0);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 0, v___x_4346_);
v___x_4348_ = v___x_4291_;
goto v_reusejp_4347_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v___x_4346_);
v___x_4348_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4347_;
}
v_reusejp_4347_:
{
return v___x_4348_;
}
}
else
{
lean_object* v___x_4350_; 
v___x_4350_ = l_Lean_Syntax_getHeadInfo(v_ref_4270_);
if (lean_obj_tag(v___x_4350_) == 0)
{
lean_object* v___x_4351_; lean_object* v_env_4352_; uint8_t v___x_4353_; 
lean_dec_ref_known(v___x_4350_, 4);
v___x_4351_ = lean_st_ref_get(v_a_4277_);
v_env_4352_ = lean_ctor_get(v___x_4351_, 0);
lean_inc_ref(v_env_4352_);
lean_dec(v___x_4351_);
lean_inc(v_declName_4271_);
v___x_4353_ = l_Lean_Linter_isDeprecated(v_env_4352_, v_declName_4271_);
if (v___x_4353_ == 0)
{
lean_object* v___x_4354_; lean_object* v___x_4356_; 
lean_dec_ref(v_env_4352_);
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
lean_dec(v_ref_4270_);
v___x_4354_ = lean_box(0);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 0, v___x_4354_);
v___x_4356_ = v___x_4291_;
goto v_reusejp_4355_;
}
else
{
lean_object* v_reuseFailAlloc_4357_; 
v_reuseFailAlloc_4357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4357_, 0, v___x_4354_);
v___x_4356_ = v_reuseFailAlloc_4357_;
goto v_reusejp_4355_;
}
v_reusejp_4355_:
{
return v___x_4356_;
}
}
else
{
lean_object* v___x_4358_; lean_object* v___f_4359_; lean_object* v___x_4360_; 
lean_del_object(v___x_4291_);
v___x_4358_ = lean_box(v___x_4301_);
v___f_4359_ = lean_alloc_closure((void*)(l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4359_, 0, v_env_4352_);
lean_closure_set(v___f_4359_, 1, v___x_4358_);
lean_inc(v_declName_4271_);
v___x_4360_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_4272_, v___f_4359_, v_declName_4271_, v_ref_4270_, v___x_4287_, v_a_4277_);
if (lean_obj_tag(v___x_4360_) == 0)
{
lean_object* v_a_4361_; lean_object* v___x_4363_; uint8_t v_isShared_4364_; uint8_t v_isSharedCheck_4371_; 
v_a_4361_ = lean_ctor_get(v___x_4360_, 0);
v_isSharedCheck_4371_ = !lean_is_exclusive(v___x_4360_);
if (v_isSharedCheck_4371_ == 0)
{
v___x_4363_ = v___x_4360_;
v_isShared_4364_ = v_isSharedCheck_4371_;
goto v_resetjp_4362_;
}
else
{
lean_inc(v_a_4361_);
lean_dec(v___x_4360_);
v___x_4363_ = lean_box(0);
v_isShared_4364_ = v_isSharedCheck_4371_;
goto v_resetjp_4362_;
}
v_resetjp_4362_:
{
uint8_t v___x_4365_; 
v___x_4365_ = lean_unbox(v_a_4361_);
if (v___x_4365_ == 0)
{
uint8_t v___x_4366_; 
lean_del_object(v___x_4363_);
v___x_4366_ = lean_unbox(v_a_4361_);
lean_dec(v_a_4361_);
v_a_4328_ = v___x_4366_;
goto v___jp_4327_;
}
else
{
lean_object* v___x_4367_; lean_object* v___x_4369_; 
lean_dec(v_a_4361_);
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
v___x_4367_ = lean_box(0);
if (v_isShared_4364_ == 0)
{
lean_ctor_set(v___x_4363_, 0, v___x_4367_);
v___x_4369_ = v___x_4363_;
goto v_reusejp_4368_;
}
else
{
lean_object* v_reuseFailAlloc_4370_; 
v_reuseFailAlloc_4370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4370_, 0, v___x_4367_);
v___x_4369_ = v_reuseFailAlloc_4370_;
goto v_reusejp_4368_;
}
v_reusejp_4368_:
{
return v___x_4369_;
}
}
}
}
else
{
lean_object* v_a_4372_; lean_object* v___x_4374_; uint8_t v_isShared_4375_; uint8_t v_isSharedCheck_4384_; 
v_a_4372_ = lean_ctor_get(v___x_4360_, 0);
v_isSharedCheck_4384_ = !lean_is_exclusive(v___x_4360_);
if (v_isSharedCheck_4384_ == 0)
{
v___x_4374_ = v___x_4360_;
v_isShared_4375_ = v_isSharedCheck_4384_;
goto v_resetjp_4373_;
}
else
{
lean_inc(v_a_4372_);
lean_dec(v___x_4360_);
v___x_4374_ = lean_box(0);
v_isShared_4375_ = v_isSharedCheck_4384_;
goto v_resetjp_4373_;
}
v_resetjp_4373_:
{
uint8_t v___x_4376_; 
v___x_4376_ = l_Lean_Exception_isInterrupt(v_a_4372_);
if (v___x_4376_ == 0)
{
uint8_t v___x_4377_; 
lean_inc(v_a_4372_);
v___x_4377_ = l_Lean_Exception_isRuntime(v_a_4372_);
if (v___x_4377_ == 0)
{
lean_del_object(v___x_4374_);
lean_dec(v_a_4372_);
v_a_4328_ = v___x_4377_;
goto v___jp_4327_;
}
else
{
lean_object* v___x_4379_; 
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
if (v_isShared_4375_ == 0)
{
v___x_4379_ = v___x_4374_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v_a_4372_);
v___x_4379_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
return v___x_4379_;
}
}
}
else
{
lean_object* v___x_4382_; 
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
if (v_isShared_4375_ == 0)
{
v___x_4382_ = v___x_4374_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4383_; 
v_reuseFailAlloc_4383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4383_, 0, v_a_4372_);
v___x_4382_ = v_reuseFailAlloc_4383_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
return v___x_4382_;
}
}
}
}
}
}
else
{
lean_object* v___x_4385_; lean_object* v___x_4387_; 
lean_dec(v___x_4350_);
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_removal_x3f_4273_);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
lean_dec(v_ref_4270_);
v___x_4385_ = lean_box(0);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 0, v___x_4385_);
v___x_4387_ = v___x_4291_;
goto v_reusejp_4386_;
}
else
{
lean_object* v_reuseFailAlloc_4388_; 
v_reuseFailAlloc_4388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4388_, 0, v___x_4385_);
v___x_4387_ = v_reuseFailAlloc_4388_;
goto v_reusejp_4386_;
}
v_reusejp_4386_:
{
return v___x_4387_;
}
}
}
v___jp_4302_:
{
lean_object* v_name_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; 
v_name_4308_ = lean_ctor_get(v___x_4300_, 0);
v___x_4309_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4310_ = l_Lean_MessageData_ofConstName(v_declName_4271_, v___x_4301_);
v___x_4311_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4311_, 0, v___x_4309_);
lean_ctor_set(v___x_4311_, 1, v___x_4310_);
v___x_4312_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1);
v___x_4313_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4313_, 0, v___x_4311_);
lean_ctor_set(v___x_4313_, 1, v___x_4312_);
v___x_4314_ = l_Lean_MessageData_ofName(v_attrName_4272_);
v___x_4315_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4313_);
lean_ctor_set(v___x_4315_, 1, v___x_4314_);
v___x_4316_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3);
v___x_4317_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4315_);
lean_ctor_set(v___x_4317_, 1, v___x_4316_);
v___x_4318_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4317_);
lean_ctor_set(v___x_4318_, 1, v_hint_4303_);
v___x_4319_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5);
lean_inc(v_name_4308_);
v___x_4320_ = l_Lean_MessageData_ofName(v_name_4308_);
v___x_4321_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4321_, 0, v___x_4319_);
lean_ctor_set(v___x_4321_, 1, v___x_4320_);
v___x_4322_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7);
v___x_4323_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4321_);
lean_ctor_set(v___x_4323_, 1, v___x_4322_);
v___x_4324_ = l_Lean_MessageData_note(v___x_4323_);
v___x_4325_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4325_, 0, v___x_4318_);
lean_ctor_set(v___x_4325_, 1, v___x_4324_);
v___x_4326_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_4325_, v___y_4304_, v___y_4305_, v___y_4306_, v___y_4307_);
lean_dec_ref(v___y_4306_);
return v___x_4326_;
}
v___jp_4327_:
{
if (lean_obj_tag(v_removal_x3f_4273_) == 0)
{
lean_object* v___x_4329_; 
v___x_4329_ = l_Lean_MessageData_nil;
v_hint_4303_ = v___x_4329_;
v___y_4304_ = v_a_4274_;
v___y_4305_ = v_a_4275_;
v___y_4306_ = v___x_4287_;
v___y_4307_ = v_a_4277_;
goto v___jp_4302_;
}
else
{
lean_object* v_val_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; 
v_val_4330_ = lean_ctor_get(v_removal_x3f_4273_, 0);
lean_inc(v_val_4330_);
lean_dec_ref_known(v_removal_x3f_4273_, 1);
v___x_4331_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9);
v___x_4332_ = lean_unsigned_to_nat(1u);
v___x_4333_ = lean_mk_empty_array_with_capacity(v___x_4332_);
v___x_4334_ = lean_array_push(v___x_4333_, v_val_4330_);
v___x_4335_ = lean_box(0);
v___x_4336_ = l_Lean_MessageData_hint(v___x_4331_, v___x_4334_, v___x_4335_, v___x_4335_, v_a_4328_, v___x_4287_, v_a_4277_);
lean_dec_ref(v___x_4334_);
if (lean_obj_tag(v___x_4336_) == 0)
{
lean_object* v_a_4337_; 
v_a_4337_ = lean_ctor_get(v___x_4336_, 0);
lean_inc(v_a_4337_);
lean_dec_ref_known(v___x_4336_, 1);
v_hint_4303_ = v_a_4337_;
v___y_4304_ = v_a_4274_;
v___y_4305_ = v_a_4275_;
v___y_4306_ = v___x_4287_;
v___y_4307_ = v_a_4277_;
goto v___jp_4302_;
}
else
{
lean_object* v_a_4338_; lean_object* v___x_4340_; uint8_t v_isShared_4341_; uint8_t v_isSharedCheck_4345_; 
lean_dec_ref_known(v___x_4287_, 3);
lean_dec(v_attrName_4272_);
lean_dec(v_declName_4271_);
v_a_4338_ = lean_ctor_get(v___x_4336_, 0);
v_isSharedCheck_4345_ = !lean_is_exclusive(v___x_4336_);
if (v_isSharedCheck_4345_ == 0)
{
v___x_4340_ = v___x_4336_;
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
else
{
lean_inc(v_a_4338_);
lean_dec(v___x_4336_);
v___x_4340_ = lean_box(0);
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
v_resetjp_4339_:
{
lean_object* v___x_4343_; 
if (v_isShared_4341_ == 0)
{
v___x_4343_ = v___x_4340_;
goto v_reusejp_4342_;
}
else
{
lean_object* v_reuseFailAlloc_4344_; 
v_reuseFailAlloc_4344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4344_, 0, v_a_4338_);
v___x_4343_ = v_reuseFailAlloc_4344_;
goto v_reusejp_4342_;
}
v_reusejp_4342_:
{
return v___x_4343_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object* v_ref_4390_, lean_object* v_declName_4391_, lean_object* v_attrName_4392_, lean_object* v_removal_x3f_4393_, lean_object* v_a_4394_, lean_object* v_a_4395_, lean_object* v_a_4396_, lean_object* v_a_4397_, lean_object* v_a_4398_){
_start:
{
lean_object* v_res_4399_; 
v_res_4399_ = l_Lean_Linter_checkDeprecatedAutomationAttr(v_ref_4390_, v_declName_4391_, v_attrName_4392_, v_removal_x3f_4393_, v_a_4394_, v_a_4395_, v_a_4396_, v_a_4397_);
lean_dec(v_a_4397_);
lean_dec_ref(v_a_4396_);
lean_dec(v_a_4395_);
lean_dec_ref(v_a_4394_);
return v_res_4399_;
}
}
static uint64_t _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4406_; uint64_t v___x_4407_; 
v___x_4406_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4407_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4406_);
return v___x_4407_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; 
v___x_4408_ = lean_uint64_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4409_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4410_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4410_, 0, v___x_4409_);
lean_ctor_set_uint64(v___x_4410_, sizeof(void*)*1, v___x_4408_);
return v___x_4410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object* v___x_4411_, lean_object* v_ref_4412_, lean_object* v_declName_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_){
_start:
{
lean_object* v___x_4417_; uint8_t v___x_4418_; uint8_t v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; 
v___x_4417_ = lean_box(1);
v___x_4418_ = 0;
v___x_4419_ = 1;
v___x_4420_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4421_ = lean_unsigned_to_nat(0u);
v___x_4422_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_4423_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4424_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_4425_ = lean_box(0);
lean_inc(v___x_4411_);
v___x_4426_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4426_, 0, v___x_4420_);
lean_ctor_set(v___x_4426_, 1, v___x_4411_);
lean_ctor_set(v___x_4426_, 2, v___x_4423_);
lean_ctor_set(v___x_4426_, 3, v___x_4424_);
lean_ctor_set(v___x_4426_, 4, v___x_4425_);
lean_ctor_set(v___x_4426_, 5, v___x_4421_);
lean_ctor_set(v___x_4426_, 6, v___x_4425_);
lean_ctor_set_uint8(v___x_4426_, sizeof(void*)*7, v___x_4418_);
lean_ctor_set_uint8(v___x_4426_, sizeof(void*)*7 + 1, v___x_4418_);
lean_ctor_set_uint8(v___x_4426_, sizeof(void*)*7 + 2, v___x_4418_);
lean_ctor_set_uint8(v___x_4426_, sizeof(void*)*7 + 3, v___x_4419_);
v___x_4427_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4428_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4429_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4430_, 0, v___x_4427_);
lean_ctor_set(v___x_4430_, 1, v___x_4428_);
lean_ctor_set(v___x_4430_, 2, v___x_4411_);
lean_ctor_set(v___x_4430_, 3, v___x_4422_);
lean_ctor_set(v___x_4430_, 4, v___x_4429_);
v___x_4431_ = lean_st_mk_ref(v___x_4430_);
v___x_4432_ = l_Lean_Linter_checkDeprecatedAt(v_ref_4412_, v_declName_4413_, v___x_4417_, v___x_4426_, v___x_4431_, v___y_4414_, v___y_4415_);
lean_dec_ref_known(v___x_4426_, 7);
if (lean_obj_tag(v___x_4432_) == 0)
{
lean_object* v_a_4433_; lean_object* v___x_4435_; uint8_t v_isShared_4436_; uint8_t v_isSharedCheck_4441_; 
v_a_4433_ = lean_ctor_get(v___x_4432_, 0);
v_isSharedCheck_4441_ = !lean_is_exclusive(v___x_4432_);
if (v_isSharedCheck_4441_ == 0)
{
v___x_4435_ = v___x_4432_;
v_isShared_4436_ = v_isSharedCheck_4441_;
goto v_resetjp_4434_;
}
else
{
lean_inc(v_a_4433_);
lean_dec(v___x_4432_);
v___x_4435_ = lean_box(0);
v_isShared_4436_ = v_isSharedCheck_4441_;
goto v_resetjp_4434_;
}
v_resetjp_4434_:
{
lean_object* v___x_4437_; lean_object* v___x_4439_; 
v___x_4437_ = lean_st_ref_get(v___x_4431_);
lean_dec(v___x_4431_);
lean_dec(v___x_4437_);
if (v_isShared_4436_ == 0)
{
v___x_4439_ = v___x_4435_;
goto v_reusejp_4438_;
}
else
{
lean_object* v_reuseFailAlloc_4440_; 
v_reuseFailAlloc_4440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4440_, 0, v_a_4433_);
v___x_4439_ = v_reuseFailAlloc_4440_;
goto v_reusejp_4438_;
}
v_reusejp_4438_:
{
return v___x_4439_;
}
}
}
else
{
lean_dec(v___x_4431_);
return v___x_4432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v___x_4442_, lean_object* v_ref_4443_, lean_object* v_declName_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
lean_object* v_res_4448_; 
v_res_4448_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(v___x_4442_, v_ref_4443_, v_declName_4444_, v___y_4445_, v___y_4446_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v_ref_4443_);
return v_res_4448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4452_; lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; 
v___f_4452_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4453_ = l_Lean_Core_checkDeprecatedAtRef;
v___x_4454_ = lean_box(0);
v___x_4455_ = lean_st_ref_swap(v___x_4453_, v___f_4452_);
lean_dec(v___x_4455_);
v___x_4456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4456_, 0, v___x_4454_);
return v___x_4456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v_a_4457_){
_start:
{
lean_object* v_res_4458_; 
v_res_4458_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
return v_res_4458_;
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
