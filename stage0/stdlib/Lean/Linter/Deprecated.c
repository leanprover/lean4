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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Core_shouldCheckDeprecated___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
extern lean_object* l_Lean_Linter_linterSetsExt;
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_ConstantVal_instantiateTypeLevelParams(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_go(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_MacroScopesView_isSuffixOf(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18_value;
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
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3;
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__0_value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___closed__0_value)} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__1 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__27(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__30(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__30___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v___y_517_; uint8_t v___y_518_; lean_object* v___y_519_; uint8_t v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v_toCold_524_; lean_object* v___y_525_; lean_object* v___y_554_; lean_object* v___y_555_; uint8_t v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; uint8_t v___y_559_; uint8_t v___y_560_; lean_object* v___y_561_; lean_object* v___y_581_; lean_object* v___y_582_; uint8_t v___y_583_; lean_object* v___y_584_; uint8_t v___y_585_; uint8_t v___y_586_; lean_object* v___y_587_; uint8_t v___y_591_; uint8_t v___y_592_; uint8_t v___x_602_; uint8_t v___y_604_; uint8_t v___x_610_; 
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
lean_ctor_set(v___x_529_, 1, v___y_523_);
lean_inc_ref(v___y_519_);
lean_inc_ref(v___y_521_);
v___x_530_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_530_, 0, v___y_521_);
lean_ctor_set(v___x_530_, 1, v___y_517_);
lean_ctor_set(v___x_530_, 2, v___y_522_);
lean_ctor_set(v___x_530_, 3, v___y_519_);
lean_ctor_set(v___x_530_, 4, v___x_529_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5, v___y_518_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5 + 1, v___y_520_);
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
v_fileName_562_ = lean_ctor_get(v___y_558_, 0);
v_fileMap_563_ = lean_ctor_get(v___y_558_, 1);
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
v___x_570_ = l_Lean_FileMap_toPosition(v_fileMap_563_, v___y_557_);
lean_dec(v___y_557_);
v___x_571_ = l_Lean_FileMap_toPosition(v_fileMap_563_, v___y_561_);
lean_dec(v___y_561_);
v___x_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
v___x_573_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_560_ == 0)
{
lean_del_object(v___x_568_);
lean_dec_ref(v___y_554_);
v___y_517_ = v___x_570_;
v___y_518_ = v___y_556_;
v___y_519_ = v___x_573_;
v___y_520_ = v___y_559_;
v___y_521_ = v_fileName_562_;
v___y_522_ = v___x_572_;
v___y_523_ = v_a_566_;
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
v___y_517_ = v___x_570_;
v___y_518_ = v___y_556_;
v___y_519_ = v___x_573_;
v___y_520_ = v___y_559_;
v___y_521_ = v_fileName_562_;
v___y_522_ = v___x_572_;
v___y_523_ = v_a_566_;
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
if (lean_obj_tag(v___x_588_) == 0)
{
lean_inc(v___y_587_);
v___y_554_ = v___y_581_;
v___y_555_ = v___y_582_;
v___y_556_ = v___y_585_;
v___y_557_ = v___y_587_;
v___y_558_ = v___y_582_;
v___y_559_ = v___y_586_;
v___y_560_ = v___y_583_;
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
v___y_556_ = v___y_585_;
v___y_557_ = v___y_587_;
v___y_558_ = v___y_582_;
v___y_559_ = v___y_586_;
v___y_560_ = v___y_583_;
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
v___y_581_ = v___f_597_;
v___y_582_ = v_toCold_593_;
v___y_583_ = v_suppressElabErrors_595_;
v___y_584_ = v_ref_598_;
v___y_585_ = v___y_591_;
v___y_586_ = v___y_592_;
v___y_587_ = v___x_600_;
goto v___jp_580_;
}
else
{
lean_object* v_val_601_; 
v_val_601_ = lean_ctor_get(v___x_599_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v___x_599_, 1);
v___y_581_ = v___f_597_;
v___y_582_ = v_toCold_593_;
v___y_583_ = v_suppressElabErrors_595_;
v___y_584_ = v_ref_598_;
v___y_585_ = v___y_591_;
v___y_586_ = v___y_592_;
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
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object* v___x_653_, lean_object* v_entry_654_, lean_object* v_s_655_){
_start:
{
lean_object* v_addEntryFn_656_; lean_object* v_importedEntries_657_; lean_object* v_state_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_666_; 
v_addEntryFn_656_ = lean_ctor_get(v___x_653_, 3);
lean_inc(v_addEntryFn_656_);
lean_dec_ref(v___x_653_);
v_importedEntries_657_ = lean_ctor_get(v_s_655_, 0);
v_state_658_ = lean_ctor_get(v_s_655_, 1);
v_isSharedCheck_666_ = !lean_is_exclusive(v_s_655_);
if (v_isSharedCheck_666_ == 0)
{
v___x_660_ = v_s_655_;
v_isShared_661_ = v_isSharedCheck_666_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_state_658_);
lean_inc(v_importedEntries_657_);
lean_dec(v_s_655_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_666_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v_state_662_; lean_object* v___x_664_; 
v_state_662_ = lean_apply_2(v_addEntryFn_656_, v_state_658_, v_entry_654_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v_state_662_);
v___x_664_ = v___x_660_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_importedEntries_657_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_state_662_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(lean_object* v_keys_667_, lean_object* v_i_668_, lean_object* v_k_669_){
_start:
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_array_get_size(v_keys_667_);
v___x_671_ = lean_nat_dec_lt(v_i_668_, v___x_670_);
if (v___x_671_ == 0)
{
lean_dec(v_i_668_);
return v___x_671_;
}
else
{
lean_object* v_k_x27_672_; uint8_t v___x_673_; 
v_k_x27_672_ = lean_array_fget_borrowed(v_keys_667_, v_i_668_);
v___x_673_ = l_Lean_instBEqExtraModUse_beq(v_k_669_, v_k_x27_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = lean_unsigned_to_nat(1u);
v___x_675_ = lean_nat_add(v_i_668_, v___x_674_);
lean_dec(v_i_668_);
v_i_668_ = v___x_675_;
goto _start;
}
else
{
lean_dec(v_i_668_);
return v___x_671_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg___boxed(lean_object* v_keys_677_, lean_object* v_i_678_, lean_object* v_k_679_){
_start:
{
uint8_t v_res_680_; lean_object* v_r_681_; 
v_res_680_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_677_, v_i_678_, v_k_679_);
lean_dec_ref(v_k_679_);
lean_dec_ref(v_keys_677_);
v_r_681_ = lean_box(v_res_680_);
return v_r_681_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(lean_object* v_x_682_, size_t v_x_683_, lean_object* v_x_684_){
_start:
{
if (lean_obj_tag(v_x_682_) == 0)
{
lean_object* v_es_685_; lean_object* v___x_686_; size_t v___x_687_; size_t v___x_688_; lean_object* v_j_689_; lean_object* v___x_690_; 
v_es_685_ = lean_ctor_get(v_x_682_, 0);
v___x_686_ = lean_box(2);
v___x_687_ = ((size_t)31ULL);
v___x_688_ = lean_usize_land(v_x_683_, v___x_687_);
v_j_689_ = lean_usize_to_nat(v___x_688_);
v___x_690_ = lean_array_get_borrowed(v___x_686_, v_es_685_, v_j_689_);
lean_dec(v_j_689_);
switch(lean_obj_tag(v___x_690_))
{
case 0:
{
lean_object* v_key_691_; uint8_t v___x_692_; 
v_key_691_ = lean_ctor_get(v___x_690_, 0);
v___x_692_ = l_Lean_instBEqExtraModUse_beq(v_x_684_, v_key_691_);
return v___x_692_;
}
case 1:
{
lean_object* v_node_693_; size_t v___x_694_; size_t v___x_695_; 
v_node_693_ = lean_ctor_get(v___x_690_, 0);
v___x_694_ = ((size_t)5ULL);
v___x_695_ = lean_usize_shift_right(v_x_683_, v___x_694_);
v_x_682_ = v_node_693_;
v_x_683_ = v___x_695_;
goto _start;
}
default: 
{
uint8_t v___x_697_; 
v___x_697_ = 0;
return v___x_697_;
}
}
}
else
{
lean_object* v_ks_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v_ks_698_ = lean_ctor_get(v_x_682_, 0);
v___x_699_ = lean_unsigned_to_nat(0u);
v___x_700_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_ks_698_, v___x_699_, v_x_684_);
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg___boxed(lean_object* v_x_701_, lean_object* v_x_702_, lean_object* v_x_703_){
_start:
{
size_t v_x_45640__boxed_704_; uint8_t v_res_705_; lean_object* v_r_706_; 
v_x_45640__boxed_704_ = lean_unbox_usize(v_x_702_);
lean_dec(v_x_702_);
v_res_705_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_701_, v_x_45640__boxed_704_, v_x_703_);
lean_dec_ref(v_x_703_);
lean_dec_ref(v_x_701_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(lean_object* v_x_707_, lean_object* v_x_708_){
_start:
{
uint64_t v___x_709_; size_t v___x_710_; uint8_t v___x_711_; 
v___x_709_ = l_Lean_instHashableExtraModUse_hash(v_x_708_);
v___x_710_ = lean_uint64_to_usize(v___x_709_);
v___x_711_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_707_, v___x_710_, v_x_708_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg___boxed(lean_object* v_x_712_, lean_object* v_x_713_){
_start:
{
uint8_t v_res_714_; lean_object* v_r_715_; 
v_res_714_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_712_, v_x_713_);
lean_dec_ref(v_x_713_);
lean_dec_ref(v_x_712_);
v_r_715_ = lean_box(v_res_714_);
return v_r_715_;
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0(void){
_start:
{
lean_object* v___x_716_; double v___x_717_; 
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = lean_float_of_nat(v___x_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(lean_object* v_cls_720_, lean_object* v_msg_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_ref_725_; lean_object* v___x_726_; lean_object* v_a_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_772_; 
v_ref_725_ = lean_ctor_get(v___y_722_, 2);
v___x_726_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_721_, v___y_722_, v___y_723_);
v_a_727_ = lean_ctor_get(v___x_726_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_726_);
if (v_isSharedCheck_772_ == 0)
{
v___x_729_ = v___x_726_;
v_isShared_730_ = v_isSharedCheck_772_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_a_727_);
lean_dec(v___x_726_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_772_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_731_; lean_object* v_traceState_732_; lean_object* v_env_733_; lean_object* v_nextMacroScope_734_; lean_object* v_ngen_735_; lean_object* v_auxDeclNGen_736_; lean_object* v_cache_737_; lean_object* v_recordedDeps_738_; lean_object* v_messages_739_; lean_object* v_infoState_740_; lean_object* v_snapshotTasks_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_771_; 
v___x_731_ = lean_st_ref_take(v___y_723_);
v_traceState_732_ = lean_ctor_get(v___x_731_, 4);
v_env_733_ = lean_ctor_get(v___x_731_, 0);
v_nextMacroScope_734_ = lean_ctor_get(v___x_731_, 1);
v_ngen_735_ = lean_ctor_get(v___x_731_, 2);
v_auxDeclNGen_736_ = lean_ctor_get(v___x_731_, 3);
v_cache_737_ = lean_ctor_get(v___x_731_, 5);
v_recordedDeps_738_ = lean_ctor_get(v___x_731_, 6);
v_messages_739_ = lean_ctor_get(v___x_731_, 7);
v_infoState_740_ = lean_ctor_get(v___x_731_, 8);
v_snapshotTasks_741_ = lean_ctor_get(v___x_731_, 9);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_771_ == 0)
{
v___x_743_ = v___x_731_;
v_isShared_744_ = v_isSharedCheck_771_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_snapshotTasks_741_);
lean_inc(v_infoState_740_);
lean_inc(v_messages_739_);
lean_inc(v_recordedDeps_738_);
lean_inc(v_cache_737_);
lean_inc(v_traceState_732_);
lean_inc(v_auxDeclNGen_736_);
lean_inc(v_ngen_735_);
lean_inc(v_nextMacroScope_734_);
lean_inc(v_env_733_);
lean_dec(v___x_731_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_771_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
uint64_t v_tid_745_; lean_object* v_traces_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_770_; 
v_tid_745_ = lean_ctor_get_uint64(v_traceState_732_, sizeof(void*)*1);
v_traces_746_ = lean_ctor_get(v_traceState_732_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v_traceState_732_);
if (v_isSharedCheck_770_ == 0)
{
v___x_748_ = v_traceState_732_;
v_isShared_749_ = v_isSharedCheck_770_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_traces_746_);
lean_dec(v_traceState_732_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_770_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v___x_750_; lean_object* v___x_751_; double v___x_752_; uint8_t v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_761_; 
v___x_750_ = lean_box(0);
v___x_751_ = lean_box(0);
v___x_752_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0, &l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0);
v___x_753_ = 0;
v___x_754_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_755_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_755_, 0, v_cls_720_);
lean_ctor_set(v___x_755_, 1, v___x_751_);
lean_ctor_set(v___x_755_, 2, v___x_754_);
lean_ctor_set_float(v___x_755_, sizeof(void*)*3, v___x_752_);
lean_ctor_set_float(v___x_755_, sizeof(void*)*3 + 8, v___x_752_);
lean_ctor_set_uint8(v___x_755_, sizeof(void*)*3 + 16, v___x_753_);
v___x_756_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__1));
v___x_757_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_757_, 0, v___x_755_);
lean_ctor_set(v___x_757_, 1, v_a_727_);
lean_ctor_set(v___x_757_, 2, v___x_756_);
lean_inc(v_ref_725_);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v_ref_725_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v___x_759_ = l_Lean_PersistentArray_push___redArg(v_traces_746_, v___x_758_);
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 0, v___x_759_);
v___x_761_ = v___x_748_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_759_);
lean_ctor_set_uint64(v_reuseFailAlloc_769_, sizeof(void*)*1, v_tid_745_);
v___x_761_ = v_reuseFailAlloc_769_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
lean_object* v___x_763_; 
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 4, v___x_761_);
v___x_763_ = v___x_743_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_env_733_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v_nextMacroScope_734_);
lean_ctor_set(v_reuseFailAlloc_768_, 2, v_ngen_735_);
lean_ctor_set(v_reuseFailAlloc_768_, 3, v_auxDeclNGen_736_);
lean_ctor_set(v_reuseFailAlloc_768_, 4, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_768_, 5, v_cache_737_);
lean_ctor_set(v_reuseFailAlloc_768_, 6, v_recordedDeps_738_);
lean_ctor_set(v_reuseFailAlloc_768_, 7, v_messages_739_);
lean_ctor_set(v_reuseFailAlloc_768_, 8, v_infoState_740_);
lean_ctor_set(v_reuseFailAlloc_768_, 9, v_snapshotTasks_741_);
v___x_763_ = v_reuseFailAlloc_768_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_764_; lean_object* v___x_766_; 
v___x_764_ = lean_st_ref_put(v___y_723_, v___x_763_);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 0, v___x_750_);
v___x_766_ = v___x_729_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_750_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___boxed(lean_object* v_cls_773_, lean_object* v_msg_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_773_, v_msg_774_, v___y_775_, v___y_776_);
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
return v_res_778_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
return v___x_780_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_781_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0);
v___x_782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
lean_ctor_set(v___x_782_, 1, v___x_781_);
return v___x_782_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_783_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6(void){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_788_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5));
v___x_789_ = l_Lean_stringToMessageData(v___x_788_);
return v___x_789_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8(void){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_792_ = l_Lean_stringToMessageData(v___x_791_);
return v___x_792_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9(void){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_794_ = l_Lean_stringToMessageData(v___x_793_);
return v___x_794_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11(void){
_start:
{
lean_object* v_cls_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v_cls_797_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4));
v___x_798_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10));
v___x_799_ = l_Lean_Name_append(v___x_798_, v_cls_797_);
return v___x_799_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13(void){
_start:
{
lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_801_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12));
v___x_802_ = l_Lean_stringToMessageData(v___x_801_);
return v___x_802_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_804_ = l_Lean_stringToMessageData(v___x_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_mod_809_, uint8_t v_isMeta_810_, lean_object* v_hint_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v_env_833_; uint8_t v_isExporting_834_; lean_object* v_entry_835_; lean_object* v___x_836_; lean_object* v_env_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v___x_842_; 
v___x_831_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2);
v___x_832_ = lean_st_ref_get(v___y_813_);
v_env_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc_ref(v_env_833_);
lean_dec(v___x_832_);
v_isExporting_834_ = lean_ctor_get_uint8(v_env_833_, sizeof(void*)*13);
lean_dec_ref(v_env_833_);
lean_inc(v_mod_809_);
v_entry_835_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_835_, 0, v_mod_809_);
lean_ctor_set_uint8(v_entry_835_, sizeof(void*)*1, v_isExporting_834_);
lean_ctor_set_uint8(v_entry_835_, sizeof(void*)*1 + 1, v_isMeta_810_);
v___x_836_ = lean_st_ref_get(v___y_813_);
v_env_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc_ref(v_env_837_);
lean_dec(v___x_836_);
v___x_838_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v___x_839_ = lean_box(1);
v___x_840_ = lean_box(0);
v___x_841_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_831_, v___x_838_, v_env_837_, v___x_839_, v___x_840_);
v___x_842_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v___x_841_, v_entry_835_);
lean_dec(v___x_841_);
if (v___x_842_ == 0)
{
lean_object* v_toCold_843_; lean_object* v_options_844_; lean_object* v_inheritedTraceOptions_845_; uint8_t v_hasTrace_846_; lean_object* v___f_847_; uint8_t v___x_848_; lean_object* v___y_850_; 
v_toCold_843_ = lean_ctor_get(v___y_812_, 0);
v_options_844_ = lean_ctor_get(v_toCold_843_, 2);
v_inheritedTraceOptions_845_ = lean_ctor_get(v_toCold_843_, 11);
v_hasTrace_846_ = lean_ctor_get_uint8(v_options_844_, sizeof(void*)*1);
v___f_847_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_847_, 0, v___x_838_);
lean_closure_set(v___f_847_, 1, v_entry_835_);
v___x_848_ = 1;
if (v_hasTrace_846_ == 0)
{
lean_dec(v_hint_811_);
lean_dec(v_mod_809_);
v___y_850_ = v___y_813_;
goto v___jp_849_;
}
else
{
lean_object* v_cls_868_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___x_888_; uint8_t v___x_889_; 
v_cls_868_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4));
v___x_888_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11);
v___x_889_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_845_, v_options_844_, v___x_888_);
if (v___x_889_ == 0)
{
lean_dec(v_hint_811_);
lean_dec(v_mod_809_);
v___y_850_ = v___y_813_;
goto v___jp_849_;
}
else
{
lean_object* v___x_890_; lean_object* v___y_892_; 
v___x_890_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13);
if (v_isExporting_834_ == 0)
{
lean_object* v___x_899_; 
v___x_899_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17));
v___y_892_ = v___x_899_;
goto v___jp_891_;
}
else
{
lean_object* v___x_900_; 
v___x_900_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18));
v___y_892_ = v___x_900_;
goto v___jp_891_;
}
v___jp_891_:
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; 
lean_inc_ref(v___y_892_);
v___x_893_ = l_Lean_stringToMessageData(v___y_892_);
v___x_894_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_890_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14);
v___x_896_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
if (v_isMeta_810_ == 0)
{
lean_object* v___x_897_; 
v___x_897_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15));
v___y_875_ = v___x_896_;
v___y_876_ = v___x_897_;
goto v___jp_874_;
}
else
{
lean_object* v___x_898_; 
v___x_898_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16));
v___y_875_ = v___x_896_;
v___y_876_ = v___x_898_;
goto v___jp_874_;
}
}
}
v___jp_869_:
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_872_, 0, v___y_870_);
lean_ctor_set(v___x_872_, 1, v___y_871_);
v___x_873_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_868_, v___x_872_, v___y_812_, v___y_813_);
if (lean_obj_tag(v___x_873_) == 0)
{
lean_dec_ref_known(v___x_873_, 1);
v___y_850_ = v___y_813_;
goto v___jp_849_;
}
else
{
lean_dec_ref(v___f_847_);
return v___x_873_;
}
}
v___jp_874_:
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; uint8_t v___x_883_; 
lean_inc_ref(v___y_876_);
v___x_877_ = l_Lean_stringToMessageData(v___y_876_);
v___x_878_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_878_, 0, v___y_875_);
lean_ctor_set(v___x_878_, 1, v___x_877_);
v___x_879_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6);
v___x_880_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_878_);
lean_ctor_set(v___x_880_, 1, v___x_879_);
v___x_881_ = l_Lean_MessageData_ofName(v_mod_809_);
v___x_882_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_880_);
lean_ctor_set(v___x_882_, 1, v___x_881_);
v___x_883_ = l_Lean_Name_isAnonymous(v_hint_811_);
if (v___x_883_ == 0)
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_884_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8);
v___x_885_ = l_Lean_MessageData_ofName(v_hint_811_);
v___x_886_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_884_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
v___y_870_ = v___x_882_;
v___y_871_ = v___x_886_;
goto v___jp_869_;
}
else
{
lean_object* v___x_887_; 
lean_dec(v_hint_811_);
v___x_887_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v___y_870_ = v___x_882_;
v___y_871_ = v___x_887_;
goto v___jp_869_;
}
}
}
v___jp_849_:
{
lean_object* v___x_851_; lean_object* v_toEnvExtension_852_; lean_object* v_env_853_; lean_object* v_nextMacroScope_854_; lean_object* v_ngen_855_; lean_object* v_auxDeclNGen_856_; lean_object* v_traceState_857_; lean_object* v_recordedDeps_858_; lean_object* v_messages_859_; lean_object* v_infoState_860_; lean_object* v_snapshotTasks_861_; lean_object* v_asyncMode_862_; uint8_t v_logWrites_863_; lean_object* v___x_864_; 
v___x_851_ = lean_st_ref_take(v___y_850_);
v_toEnvExtension_852_ = lean_ctor_get(v___x_838_, 0);
v_env_853_ = lean_ctor_get(v___x_851_, 0);
lean_inc_ref(v_env_853_);
v_nextMacroScope_854_ = lean_ctor_get(v___x_851_, 1);
lean_inc(v_nextMacroScope_854_);
v_ngen_855_ = lean_ctor_get(v___x_851_, 2);
lean_inc_ref(v_ngen_855_);
v_auxDeclNGen_856_ = lean_ctor_get(v___x_851_, 3);
lean_inc_ref(v_auxDeclNGen_856_);
v_traceState_857_ = lean_ctor_get(v___x_851_, 4);
lean_inc_ref(v_traceState_857_);
v_recordedDeps_858_ = lean_ctor_get(v___x_851_, 6);
lean_inc_ref(v_recordedDeps_858_);
v_messages_859_ = lean_ctor_get(v___x_851_, 7);
lean_inc_ref(v_messages_859_);
v_infoState_860_ = lean_ctor_get(v___x_851_, 8);
lean_inc_ref(v_infoState_860_);
v_snapshotTasks_861_ = lean_ctor_get(v___x_851_, 9);
lean_inc_ref(v_snapshotTasks_861_);
lean_dec(v___x_851_);
v_asyncMode_862_ = lean_ctor_get(v_toEnvExtension_852_, 2);
v_logWrites_863_ = lean_ctor_get_uint8(v_toEnvExtension_852_, sizeof(void*)*6);
v___x_864_ = lean_box(0);
if (v_logWrites_863_ == 0)
{
lean_object* v___x_865_; 
lean_inc_ref(v_toEnvExtension_852_);
v___x_865_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_852_, v_env_853_, v___f_847_, v_asyncMode_862_, v___x_840_, v___x_848_);
v___y_816_ = v_snapshotTasks_861_;
v___y_817_ = v___x_864_;
v___y_818_ = v_traceState_857_;
v___y_819_ = v_infoState_860_;
v___y_820_ = v_nextMacroScope_854_;
v___y_821_ = v_ngen_855_;
v___y_822_ = v___y_850_;
v___y_823_ = v_recordedDeps_858_;
v___y_824_ = v_messages_859_;
v___y_825_ = v_auxDeclNGen_856_;
v___y_826_ = v___x_865_;
goto v___jp_815_;
}
else
{
lean_object* v___x_866_; lean_object* v___x_867_; 
lean_inc_ref_n(v_toEnvExtension_852_, 2);
v___x_866_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_852_, v_env_853_);
lean_dec_ref(v_env_853_);
v___x_867_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_852_, v___x_866_, v___f_847_, v_asyncMode_862_, v___x_840_, v___x_848_);
v___y_816_ = v_snapshotTasks_861_;
v___y_817_ = v___x_864_;
v___y_818_ = v_traceState_857_;
v___y_819_ = v_infoState_860_;
v___y_820_ = v_nextMacroScope_854_;
v___y_821_ = v_ngen_855_;
v___y_822_ = v___y_850_;
v___y_823_ = v_recordedDeps_858_;
v___y_824_ = v_messages_859_;
v___y_825_ = v_auxDeclNGen_856_;
v___y_826_ = v___x_867_;
goto v___jp_815_;
}
}
}
else
{
lean_object* v___x_901_; lean_object* v___x_902_; 
lean_dec_ref_known(v_entry_835_, 1);
lean_dec(v_hint_811_);
lean_dec(v_mod_809_);
v___x_901_ = lean_box(0);
v___x_902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
return v___x_902_;
}
v___jp_815_:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_827_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1);
v___x_828_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_828_, 0, v___y_826_);
lean_ctor_set(v___x_828_, 1, v___y_820_);
lean_ctor_set(v___x_828_, 2, v___y_821_);
lean_ctor_set(v___x_828_, 3, v___y_825_);
lean_ctor_set(v___x_828_, 4, v___y_818_);
lean_ctor_set(v___x_828_, 5, v___x_827_);
lean_ctor_set(v___x_828_, 6, v___y_823_);
lean_ctor_set(v___x_828_, 7, v___y_824_);
lean_ctor_set(v___x_828_, 8, v___y_819_);
lean_ctor_set(v___x_828_, 9, v___y_816_);
v___x_829_ = lean_st_ref_put(v___y_822_, v___x_828_);
v___x_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_830_, 0, v___y_817_);
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_mod_903_, lean_object* v_isMeta_904_, lean_object* v_hint_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
uint8_t v_isMeta_boxed_909_; lean_object* v_res_910_; 
v_isMeta_boxed_909_ = lean_unbox(v_isMeta_904_);
v_res_910_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_mod_903_, v_isMeta_boxed_909_, v_hint_905_, v___y_906_, v___y_907_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object* v___x_911_, lean_object* v_declName_912_, lean_object* v_as_913_, size_t v_sz_914_, size_t v_i_915_, lean_object* v_b_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
uint8_t v___x_920_; 
v___x_920_ = lean_usize_dec_lt(v_i_915_, v_sz_914_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; 
lean_dec(v_declName_912_);
v___x_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_921_, 0, v_b_916_);
return v___x_921_;
}
else
{
lean_object* v___x_922_; lean_object* v_modules_923_; lean_object* v___x_924_; lean_object* v_a_925_; lean_object* v___x_926_; lean_object* v_toImport_927_; lean_object* v_module_928_; lean_object* v___x_929_; uint8_t v___x_930_; lean_object* v___x_931_; 
v___x_922_ = l_Lean_Environment_header(v___x_911_);
v_modules_923_ = lean_ctor_get(v___x_922_, 3);
lean_inc_ref(v_modules_923_);
lean_dec_ref(v___x_922_);
v___x_924_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_925_ = lean_array_uget_borrowed(v_as_913_, v_i_915_);
v___x_926_ = lean_array_get(v___x_924_, v_modules_923_, v_a_925_);
lean_dec_ref(v_modules_923_);
v_toImport_927_ = lean_ctor_get(v___x_926_, 0);
lean_inc_ref(v_toImport_927_);
lean_dec(v___x_926_);
v_module_928_ = lean_ctor_get(v_toImport_927_, 0);
lean_inc(v_module_928_);
lean_dec_ref(v_toImport_927_);
v___x_929_ = lean_box(0);
v___x_930_ = 0;
lean_inc(v_declName_912_);
v___x_931_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_928_, v___x_930_, v_declName_912_, v___y_917_, v___y_918_);
if (lean_obj_tag(v___x_931_) == 0)
{
size_t v___x_932_; size_t v___x_933_; 
lean_dec_ref_known(v___x_931_, 1);
v___x_932_ = ((size_t)1ULL);
v___x_933_ = lean_usize_add(v_i_915_, v___x_932_);
v_i_915_ = v___x_933_;
v_b_916_ = v___x_929_;
goto _start;
}
else
{
lean_dec(v_declName_912_);
return v___x_931_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5___boxed(lean_object* v___x_935_, lean_object* v_declName_936_, lean_object* v_as_937_, lean_object* v_sz_938_, lean_object* v_i_939_, lean_object* v_b_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
size_t v_sz_boxed_944_; size_t v_i_boxed_945_; lean_object* v_res_946_; 
v_sz_boxed_944_ = lean_unbox_usize(v_sz_938_);
lean_dec(v_sz_938_);
v_i_boxed_945_ = lean_unbox_usize(v_i_939_);
lean_dec(v_i_939_);
v_res_946_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v___x_935_, v_declName_936_, v_as_937_, v_sz_boxed_944_, v_i_boxed_945_, v_b_940_, v___y_941_, v___y_942_);
lean_dec(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec_ref(v_as_937_);
lean_dec_ref(v___x_935_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(lean_object* v_a_947_, lean_object* v_x_948_){
_start:
{
if (lean_obj_tag(v_x_948_) == 0)
{
lean_object* v___x_949_; 
v___x_949_ = lean_box(0);
return v___x_949_;
}
else
{
lean_object* v_key_950_; lean_object* v_value_951_; lean_object* v_tail_952_; uint8_t v___x_953_; 
v_key_950_ = lean_ctor_get(v_x_948_, 0);
v_value_951_ = lean_ctor_get(v_x_948_, 1);
v_tail_952_ = lean_ctor_get(v_x_948_, 2);
v___x_953_ = lean_name_eq(v_key_950_, v_a_947_);
if (v___x_953_ == 0)
{
v_x_948_ = v_tail_952_;
goto _start;
}
else
{
lean_object* v___x_955_; 
lean_inc(v_value_951_);
v___x_955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_955_, 0, v_value_951_);
return v___x_955_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg___boxed(lean_object* v_a_956_, lean_object* v_x_957_){
_start:
{
lean_object* v_res_958_; 
v_res_958_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_956_, v_x_957_);
lean_dec(v_x_957_);
lean_dec(v_a_956_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object* v_m_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_buckets_961_; lean_object* v___x_962_; uint64_t v___y_964_; 
v_buckets_961_ = lean_ctor_get(v_m_959_, 1);
v___x_962_ = lean_array_get_size(v_buckets_961_);
if (lean_obj_tag(v_a_960_) == 0)
{
uint64_t v___x_978_; 
v___x_978_ = 1723ULL;
v___y_964_ = v___x_978_;
goto v___jp_963_;
}
else
{
uint64_t v_hash_979_; 
v_hash_979_ = lean_ctor_get_uint64(v_a_960_, sizeof(void*)*2);
v___y_964_ = v_hash_979_;
goto v___jp_963_;
}
v___jp_963_:
{
uint64_t v___x_965_; uint64_t v___x_966_; uint64_t v_fold_967_; uint64_t v___x_968_; uint64_t v___x_969_; uint64_t v___x_970_; size_t v___x_971_; size_t v___x_972_; size_t v___x_973_; size_t v___x_974_; size_t v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_965_ = 32ULL;
v___x_966_ = lean_uint64_shift_right(v___y_964_, v___x_965_);
v_fold_967_ = lean_uint64_xor(v___y_964_, v___x_966_);
v___x_968_ = 16ULL;
v___x_969_ = lean_uint64_shift_right(v_fold_967_, v___x_968_);
v___x_970_ = lean_uint64_xor(v_fold_967_, v___x_969_);
v___x_971_ = lean_uint64_to_usize(v___x_970_);
v___x_972_ = lean_usize_of_nat(v___x_962_);
v___x_973_ = ((size_t)1ULL);
v___x_974_ = lean_usize_sub(v___x_972_, v___x_973_);
v___x_975_ = lean_usize_land(v___x_971_, v___x_974_);
v___x_976_ = lean_array_uget_borrowed(v_buckets_961_, v___x_975_);
v___x_977_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_960_, v___x_976_);
return v___x_977_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object* v_m_980_, lean_object* v_a_981_){
_start:
{
lean_object* v_res_982_; 
v_res_982_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_980_, v_a_981_);
lean_dec(v_a_981_);
lean_dec_ref(v_m_980_);
return v_res_982_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0(void){
_start:
{
lean_object* v___x_983_; 
v___x_983_ = l_Std_HashMap_instInhabited___redArg();
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object* v_declName_986_, uint8_t v_isMeta_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v_env_996_; lean_object* v___y_998_; lean_object* v___x_1011_; 
v___x_991_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0);
v___x_992_ = lean_st_ref_get(v___y_989_);
v_env_996_ = lean_ctor_get(v___x_992_, 0);
lean_inc_ref(v_env_996_);
lean_dec(v___x_992_);
v___x_1011_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_996_, v_declName_986_);
if (lean_obj_tag(v___x_1011_) == 0)
{
lean_dec_ref(v_env_996_);
lean_dec(v_declName_986_);
goto v___jp_993_;
}
else
{
lean_object* v_val_1012_; lean_object* v___x_1013_; lean_object* v_modules_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v_val_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v___x_1011_, 1);
v___x_1013_ = l_Lean_Environment_header(v_env_996_);
v_modules_1014_ = lean_ctor_get(v___x_1013_, 3);
lean_inc_ref(v_modules_1014_);
lean_dec_ref(v___x_1013_);
v___x_1015_ = lean_array_get_size(v_modules_1014_);
v___x_1016_ = lean_nat_dec_lt(v_val_1012_, v___x_1015_);
if (v___x_1016_ == 0)
{
lean_dec_ref(v_modules_1014_);
lean_dec(v_val_1012_);
lean_dec_ref(v_env_996_);
lean_dec(v_declName_986_);
goto v___jp_993_;
}
else
{
lean_object* v___x_1017_; lean_object* v___x_1018_; uint8_t v___y_1020_; 
v___x_1017_ = lean_array_fget(v_modules_1014_, v_val_1012_);
lean_dec(v_val_1012_);
lean_dec_ref(v_modules_1014_);
v___x_1018_ = lean_st_ref_get(v___y_989_);
if (v_isMeta_987_ == 0)
{
lean_dec(v___x_1018_);
v___y_1020_ = v_isMeta_987_;
goto v___jp_1019_;
}
else
{
lean_object* v_env_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v_env_1031_ = lean_ctor_get(v___x_1018_, 0);
lean_inc_ref(v_env_1031_);
lean_dec(v___x_1018_);
v___x_1032_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1031_, v_declName_986_);
lean_inc(v_declName_986_);
v___x_1033_ = l_Lean_isMarkedMeta(v_env_1031_, v_declName_986_, v___x_1032_);
lean_dec(v___x_1032_);
if (v___x_1033_ == 0)
{
v___y_1020_ = v_isMeta_987_;
goto v___jp_1019_;
}
else
{
uint8_t v___x_1034_; 
v___x_1034_ = 0;
v___y_1020_ = v___x_1034_;
goto v___jp_1019_;
}
}
v___jp_1019_:
{
lean_object* v_toImport_1021_; lean_object* v_module_1022_; lean_object* v___x_1023_; 
v_toImport_1021_ = lean_ctor_get(v___x_1017_, 0);
lean_inc_ref(v_toImport_1021_);
lean_dec(v___x_1017_);
v_module_1022_ = lean_ctor_get(v_toImport_1021_, 0);
lean_inc(v_module_1022_);
lean_dec_ref(v_toImport_1021_);
lean_inc(v_declName_986_);
v___x_1023_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_1022_, v___y_1020_, v_declName_986_, v___y_988_, v___y_989_);
if (lean_obj_tag(v___x_1023_) == 0)
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
lean_dec_ref_known(v___x_1023_, 1);
v___x_1024_ = l_Lean_indirectModUseExt;
v___x_1025_ = lean_box(1);
v___x_1026_ = lean_box(0);
lean_inc_ref(v_env_996_);
v___x_1027_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_991_, v___x_1024_, v_env_996_, v___x_1025_, v___x_1026_);
v___x_1028_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v___x_1027_, v_declName_986_);
lean_dec(v___x_1027_);
if (lean_obj_tag(v___x_1028_) == 0)
{
lean_object* v___x_1029_; 
v___x_1029_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1));
v___y_998_ = v___x_1029_;
goto v___jp_997_;
}
else
{
lean_object* v_val_1030_; 
v_val_1030_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_val_1030_);
lean_dec_ref_known(v___x_1028_, 1);
v___y_998_ = v_val_1030_;
goto v___jp_997_;
}
}
else
{
lean_dec_ref(v_env_996_);
lean_dec(v_declName_986_);
return v___x_1023_;
}
}
}
}
v___jp_993_:
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = lean_box(0);
v___x_995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
return v___x_995_;
}
v___jp_997_:
{
lean_object* v___x_999_; size_t v_sz_1000_; size_t v___x_1001_; lean_object* v___x_1002_; 
v___x_999_ = lean_box(0);
v_sz_1000_ = lean_array_size(v___y_998_);
v___x_1001_ = ((size_t)0ULL);
v___x_1002_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v_env_996_, v_declName_986_, v___y_998_, v_sz_1000_, v___x_1001_, v___x_999_, v___y_988_, v___y_989_);
lean_dec_ref(v___y_998_);
lean_dec_ref(v_env_996_);
if (lean_obj_tag(v___x_1002_) == 0)
{
lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1009_; 
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_1002_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; 
v_unused_1010_ = lean_ctor_get(v___x_1002_, 0);
lean_dec(v_unused_1010_);
v___x_1004_ = v___x_1002_;
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
else
{
lean_dec(v___x_1002_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1007_; 
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 0, v___x_999_);
v___x_1007_ = v___x_1004_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_999_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
}
else
{
return v___x_1002_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object* v_declName_1035_, lean_object* v_isMeta_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
uint8_t v_isMeta_boxed_1040_; lean_object* v_res_1041_; 
v_isMeta_boxed_1040_ = lean_unbox(v_isMeta_1036_);
v_res_1041_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_declName_1035_, v_isMeta_boxed_1040_, v___y_1037_, v___y_1038_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(lean_object* v_o_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v_env_1047_; lean_object* v___x_1048_; lean_object* v_toEnvExtension_1049_; lean_object* v_asyncMode_1050_; lean_object* v___x_1051_; uint8_t v___x_1052_; lean_object* v___x_1053_; lean_object* v_merged_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1062_; 
v___x_1045_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1046_ = lean_st_ref_get(v___y_1043_);
v_env_1047_ = lean_ctor_get(v___x_1046_, 0);
lean_inc_ref(v_env_1047_);
lean_dec(v___x_1046_);
v___x_1048_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1049_ = lean_ctor_get(v___x_1048_, 0);
v_asyncMode_1050_ = lean_ctor_get(v_toEnvExtension_1049_, 2);
v___x_1051_ = lean_box(0);
v___x_1052_ = 0;
v___x_1053_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1045_, v___x_1048_, v_env_1047_, v_asyncMode_1050_, v___x_1051_, v___x_1052_);
v_merged_1054_ = lean_ctor_get(v___x_1053_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1053_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; 
v_unused_1063_ = lean_ctor_get(v___x_1053_, 1);
lean_dec(v_unused_1063_);
v___x_1056_ = v___x_1053_;
v_isShared_1057_ = v_isSharedCheck_1062_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_merged_1054_);
lean_dec(v___x_1053_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1062_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1059_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v_merged_1054_);
lean_ctor_set(v___x_1056_, 0, v_o_1042_);
v___x_1059_ = v___x_1056_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_o_1042_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_merged_1054_);
v___x_1059_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
return v___x_1060_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___boxed(lean_object* v_o_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_1064_, v___y_1065_);
lean_dec(v___y_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1068_);
v___x_1072_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v___x_1071_, v___y_1069_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_1073_, v___y_1074_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
return v_res_1076_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1077_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_1078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1078_, 0, v___x_1077_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object* v___dummy_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_ref_1087_; lean_object* v___x_1088_; lean_object* v_a_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1097_; 
v_ref_1087_ = lean_ctor_get(v___y_1084_, 2);
v___x_1088_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_1083_, v___y_1084_, v___y_1085_);
v_a_1089_ = lean_ctor_get(v___x_1088_, 0);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1088_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1091_ = v___x_1088_;
v_isShared_1092_ = v_isSharedCheck_1097_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_a_1089_);
lean_dec(v___x_1088_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1097_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1093_; lean_object* v___x_1095_; 
lean_inc(v_ref_1087_);
v___x_1093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1093_, 0, v_ref_1087_);
lean_ctor_set(v___x_1093_, 1, v_a_1089_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set_tag(v___x_1091_, 1);
lean_ctor_set(v___x_1091_, 0, v___x_1093_);
v___x_1095_ = v___x_1091_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_1098_, v___y_1099_, v___y_1100_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg(lean_object* v_opt_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v___x_1106_; uint8_t v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1106_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1104_);
v___x_1107_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1106_, v_opt_1103_);
lean_dec_ref(v___x_1106_);
v___x_1108_ = lean_box(v___x_1107_);
v___x_1109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
v___x_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1109_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg___boxed(lean_object* v_opt_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg(v_opt_1111_, v___y_1112_);
lean_dec_ref(v___y_1112_);
lean_dec_ref(v_opt_1111_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50(lean_object* v_msgData_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
lean_object* v___x_1121_; lean_object* v_env_1122_; uint8_t v___x_1123_; lean_object* v_env_1124_; lean_object* v___x_1125_; lean_object* v_toCold_1126_; lean_object* v_mctx_1127_; lean_object* v_lctx_1128_; lean_object* v_options_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1121_ = lean_st_ref_get(v___y_1119_);
v_env_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc_ref(v_env_1122_);
lean_dec(v___x_1121_);
v___x_1123_ = 0;
v_env_1124_ = l_Lean_Environment_setRecordingDeps(v_env_1122_, v___x_1123_);
v___x_1125_ = lean_st_ref_get(v___y_1117_);
v_toCold_1126_ = lean_ctor_get(v___y_1118_, 0);
v_mctx_1127_ = lean_ctor_get(v___x_1125_, 0);
lean_inc_ref(v_mctx_1127_);
lean_dec(v___x_1125_);
v_lctx_1128_ = lean_ctor_get(v___y_1116_, 2);
v_options_1129_ = lean_ctor_get(v_toCold_1126_, 2);
lean_inc_ref(v_options_1129_);
lean_inc_ref(v_lctx_1128_);
v___x_1130_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1130_, 0, v_env_1124_);
lean_ctor_set(v___x_1130_, 1, v_mctx_1127_);
lean_ctor_set(v___x_1130_, 2, v_lctx_1128_);
lean_ctor_set(v___x_1130_, 3, v_options_1129_);
v___x_1131_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v_msgData_1115_);
v___x_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50___boxed(lean_object* v_msgData_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50(v_msgData_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51(lean_object* v_ref_1142_, lean_object* v_msgData_1143_, uint8_t v_severity_1144_, uint8_t v_isSilent_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
lean_object* v_a_1152_; lean_object* v___y_1156_; uint8_t v___y_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v___y_1162_; lean_object* v_toCold_1163_; lean_object* v___y_1164_; lean_object* v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; uint8_t v___y_1195_; uint8_t v___y_1196_; lean_object* v___y_1197_; uint8_t v___y_1198_; lean_object* v___y_1199_; lean_object* v___y_1218_; lean_object* v___y_1219_; uint8_t v___y_1220_; uint8_t v___y_1221_; uint8_t v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; uint8_t v___y_1228_; uint8_t v___y_1229_; uint8_t v___x_1239_; uint8_t v___y_1241_; uint8_t v___x_1247_; 
v___x_1239_ = 2;
v___x_1247_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1144_, v___x_1239_);
if (v___x_1247_ == 0)
{
v___y_1241_ = v___x_1247_;
goto v___jp_1240_;
}
else
{
uint8_t v___x_1248_; 
lean_inc_ref(v_msgData_1143_);
v___x_1248_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1143_);
if (v___x_1248_ == 0)
{
v___y_1241_ = v___x_1248_;
goto v___jp_1240_;
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1250_; 
lean_dec_ref(v_msgData_1143_);
v___x_1249_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___closed__0));
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
return v___x_1250_;
}
}
v___jp_1151_:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1153_, 0, v_a_1152_);
v___x_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
return v___x_1154_;
}
v___jp_1155_:
{
lean_object* v_currNamespace_1165_; lean_object* v_openDecls_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v_env_1171_; lean_object* v_nextMacroScope_1172_; lean_object* v_ngen_1173_; lean_object* v_auxDeclNGen_1174_; lean_object* v_traceState_1175_; lean_object* v_cache_1176_; lean_object* v_recordedDeps_1177_; lean_object* v_messages_1178_; lean_object* v_infoState_1179_; lean_object* v_snapshotTasks_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1190_; 
v_currNamespace_1165_ = lean_ctor_get(v_toCold_1163_, 4);
v_openDecls_1166_ = lean_ctor_get(v_toCold_1163_, 5);
lean_inc(v_openDecls_1166_);
lean_inc(v_currNamespace_1165_);
v___x_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1167_, 0, v_currNamespace_1165_);
lean_ctor_set(v___x_1167_, 1, v_openDecls_1166_);
v___x_1168_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v___y_1158_);
lean_inc_ref(v___y_1156_);
lean_inc_ref(v___y_1162_);
v___x_1169_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1169_, 0, v___y_1162_);
lean_ctor_set(v___x_1169_, 1, v___y_1161_);
lean_ctor_set(v___x_1169_, 2, v___y_1160_);
lean_ctor_set(v___x_1169_, 3, v___y_1156_);
lean_ctor_set(v___x_1169_, 4, v___x_1168_);
lean_ctor_set_uint8(v___x_1169_, sizeof(void*)*5, v___y_1157_);
lean_ctor_set_uint8(v___x_1169_, sizeof(void*)*5 + 1, v___y_1159_);
lean_ctor_set_uint8(v___x_1169_, sizeof(void*)*5 + 2, v_isSilent_1145_);
v___x_1170_ = lean_st_ref_take(v___y_1164_);
v_env_1171_ = lean_ctor_get(v___x_1170_, 0);
v_nextMacroScope_1172_ = lean_ctor_get(v___x_1170_, 1);
v_ngen_1173_ = lean_ctor_get(v___x_1170_, 2);
v_auxDeclNGen_1174_ = lean_ctor_get(v___x_1170_, 3);
v_traceState_1175_ = lean_ctor_get(v___x_1170_, 4);
v_cache_1176_ = lean_ctor_get(v___x_1170_, 5);
v_recordedDeps_1177_ = lean_ctor_get(v___x_1170_, 6);
v_messages_1178_ = lean_ctor_get(v___x_1170_, 7);
v_infoState_1179_ = lean_ctor_get(v___x_1170_, 8);
v_snapshotTasks_1180_ = lean_ctor_get(v___x_1170_, 9);
v_isSharedCheck_1190_ = !lean_is_exclusive(v___x_1170_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1182_ = v___x_1170_;
v_isShared_1183_ = v_isSharedCheck_1190_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_snapshotTasks_1180_);
lean_inc(v_infoState_1179_);
lean_inc(v_messages_1178_);
lean_inc(v_recordedDeps_1177_);
lean_inc(v_cache_1176_);
lean_inc(v_traceState_1175_);
lean_inc(v_auxDeclNGen_1174_);
lean_inc(v_ngen_1173_);
lean_inc(v_nextMacroScope_1172_);
lean_inc(v_env_1171_);
lean_dec(v___x_1170_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1190_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1187_; 
v___x_1184_ = lean_box(0);
v___x_1185_ = l_Lean_MessageLog_add(v___x_1169_, v_messages_1178_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 7, v___x_1185_);
v___x_1187_ = v___x_1182_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_env_1171_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v_nextMacroScope_1172_);
lean_ctor_set(v_reuseFailAlloc_1189_, 2, v_ngen_1173_);
lean_ctor_set(v_reuseFailAlloc_1189_, 3, v_auxDeclNGen_1174_);
lean_ctor_set(v_reuseFailAlloc_1189_, 4, v_traceState_1175_);
lean_ctor_set(v_reuseFailAlloc_1189_, 5, v_cache_1176_);
lean_ctor_set(v_reuseFailAlloc_1189_, 6, v_recordedDeps_1177_);
lean_ctor_set(v_reuseFailAlloc_1189_, 7, v___x_1185_);
lean_ctor_set(v_reuseFailAlloc_1189_, 8, v_infoState_1179_);
lean_ctor_set(v_reuseFailAlloc_1189_, 9, v_snapshotTasks_1180_);
v___x_1187_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_st_ref_put(v___y_1164_, v___x_1187_);
v_a_1152_ = v___x_1184_;
goto v___jp_1151_;
}
}
}
v___jp_1191_:
{
lean_object* v_fileName_1200_; lean_object* v_fileMap_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1216_; 
v_fileName_1200_ = lean_ctor_get(v___y_1194_, 0);
v_fileMap_1201_ = lean_ctor_get(v___y_1194_, 1);
v___x_1202_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1143_);
v___x_1203_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50(v___x_1202_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v_a_1204_ = lean_ctor_get(v___x_1203_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1203_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1206_ = v___x_1203_;
v_isShared_1207_ = v_isSharedCheck_1216_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_dec(v___x_1203_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1216_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1211_; 
lean_inc_ref_n(v_fileMap_1201_, 2);
v___x_1208_ = l_Lean_FileMap_toPosition(v_fileMap_1201_, v___y_1197_);
lean_dec(v___y_1197_);
v___x_1209_ = l_Lean_FileMap_toPosition(v_fileMap_1201_, v___y_1199_);
lean_dec(v___y_1199_);
if (v_isShared_1207_ == 0)
{
lean_ctor_set_tag(v___x_1206_, 1);
lean_ctor_set(v___x_1206_, 0, v___x_1209_);
v___x_1211_ = v___x_1206_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v___x_1209_);
v___x_1211_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
lean_object* v___x_1212_; 
v___x_1212_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_1198_ == 0)
{
lean_dec_ref(v___y_1193_);
v___y_1156_ = v___x_1212_;
v___y_1157_ = v___y_1195_;
v___y_1158_ = v_a_1204_;
v___y_1159_ = v___y_1196_;
v___y_1160_ = v___x_1211_;
v___y_1161_ = v___x_1208_;
v___y_1162_ = v_fileName_1200_;
v_toCold_1163_ = v___y_1192_;
v___y_1164_ = v___y_1149_;
goto v___jp_1155_;
}
else
{
uint8_t v___x_1213_; 
lean_inc(v_a_1204_);
v___x_1213_ = l_Lean_MessageData_hasTag(v___y_1193_, v_a_1204_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; 
lean_dec_ref(v___x_1211_);
lean_dec_ref(v___x_1208_);
lean_dec(v_a_1204_);
v___x_1214_ = lean_box(0);
v_a_1152_ = v___x_1214_;
goto v___jp_1151_;
}
else
{
v___y_1156_ = v___x_1212_;
v___y_1157_ = v___y_1195_;
v___y_1158_ = v_a_1204_;
v___y_1159_ = v___y_1196_;
v___y_1160_ = v___x_1211_;
v___y_1161_ = v___x_1208_;
v___y_1162_ = v_fileName_1200_;
v_toCold_1163_ = v___y_1192_;
v___y_1164_ = v___y_1149_;
goto v___jp_1155_;
}
}
}
}
}
v___jp_1217_:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_Syntax_getTailPos_x3f(v___y_1223_, v___y_1221_);
lean_dec(v___y_1223_);
if (lean_obj_tag(v___x_1225_) == 0)
{
lean_inc(v___y_1224_);
v___y_1192_ = v___y_1218_;
v___y_1193_ = v___y_1219_;
v___y_1194_ = v___y_1218_;
v___y_1195_ = v___y_1221_;
v___y_1196_ = v___y_1222_;
v___y_1197_ = v___y_1224_;
v___y_1198_ = v___y_1220_;
v___y_1199_ = v___y_1224_;
goto v___jp_1191_;
}
else
{
lean_object* v_val_1226_; 
v_val_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_val_1226_);
lean_dec_ref_known(v___x_1225_, 1);
v___y_1192_ = v___y_1218_;
v___y_1193_ = v___y_1219_;
v___y_1194_ = v___y_1218_;
v___y_1195_ = v___y_1221_;
v___y_1196_ = v___y_1222_;
v___y_1197_ = v___y_1224_;
v___y_1198_ = v___y_1220_;
v___y_1199_ = v_val_1226_;
goto v___jp_1191_;
}
}
v___jp_1227_:
{
lean_object* v_toCold_1230_; lean_object* v_ref_1231_; uint8_t v_suppressElabErrors_1232_; lean_object* v___x_1233_; lean_object* v___f_1234_; lean_object* v_ref_1235_; lean_object* v___x_1236_; 
v_toCold_1230_ = lean_ctor_get(v___y_1148_, 0);
v_ref_1231_ = lean_ctor_get(v___y_1148_, 2);
v_suppressElabErrors_1232_ = lean_ctor_get_uint8(v___y_1148_, sizeof(void*)*3 + 2);
v___x_1233_ = lean_box(v_suppressElabErrors_1232_);
v___f_1234_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1234_, 0, v___x_1233_);
v_ref_1235_ = l_Lean_replaceRef(v_ref_1142_, v_ref_1231_);
v___x_1236_ = l_Lean_Syntax_getPos_x3f(v_ref_1235_, v___y_1228_);
if (lean_obj_tag(v___x_1236_) == 0)
{
lean_object* v___x_1237_; 
v___x_1237_ = lean_unsigned_to_nat(0u);
v___y_1218_ = v_toCold_1230_;
v___y_1219_ = v___f_1234_;
v___y_1220_ = v_suppressElabErrors_1232_;
v___y_1221_ = v___y_1228_;
v___y_1222_ = v___y_1229_;
v___y_1223_ = v_ref_1235_;
v___y_1224_ = v___x_1237_;
goto v___jp_1217_;
}
else
{
lean_object* v_val_1238_; 
v_val_1238_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_val_1238_);
lean_dec_ref_known(v___x_1236_, 1);
v___y_1218_ = v_toCold_1230_;
v___y_1219_ = v___f_1234_;
v___y_1220_ = v_suppressElabErrors_1232_;
v___y_1221_ = v___y_1228_;
v___y_1222_ = v___y_1229_;
v___y_1223_ = v_ref_1235_;
v___y_1224_ = v_val_1238_;
goto v___jp_1217_;
}
}
v___jp_1240_:
{
uint8_t v___x_1242_; uint8_t v___x_1243_; 
v___x_1242_ = 1;
v___x_1243_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1144_, v___x_1242_);
if (v___x_1243_ == 0)
{
v___y_1228_ = v___y_1241_;
v___y_1229_ = v_severity_1144_;
goto v___jp_1227_;
}
else
{
lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; 
v___x_1244_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1148_);
v___x_1245_ = l_Lean_warningAsError;
v___x_1246_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1244_, v___x_1245_);
lean_dec_ref(v___x_1244_);
if (v___x_1246_ == 0)
{
v___y_1228_ = v___y_1241_;
v___y_1229_ = v_severity_1144_;
goto v___jp_1227_;
}
else
{
v___y_1228_ = v___y_1241_;
v___y_1229_ = v___x_1239_;
goto v___jp_1227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___boxed(lean_object* v_ref_1251_, lean_object* v_msgData_1252_, lean_object* v_severity_1253_, lean_object* v_isSilent_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
uint8_t v_severity_boxed_1260_; uint8_t v_isSilent_boxed_1261_; lean_object* v_res_1262_; 
v_severity_boxed_1260_ = lean_unbox(v_severity_1253_);
v_isSilent_boxed_1261_ = lean_unbox(v_isSilent_1254_);
v_res_1262_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51(v_ref_1251_, v_msgData_1252_, v_severity_boxed_1260_, v_isSilent_boxed_1261_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec(v___y_1256_);
lean_dec_ref(v___y_1255_);
lean_dec(v_ref_1251_);
return v_res_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49(lean_object* v_msgData_1263_, uint8_t v_severity_1264_, uint8_t v_isSilent_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v_ref_1271_; lean_object* v___x_1272_; 
v_ref_1271_ = lean_ctor_get(v___y_1268_, 2);
v___x_1272_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51(v_ref_1271_, v_msgData_1263_, v_severity_1264_, v_isSilent_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49___boxed(lean_object* v_msgData_1273_, lean_object* v_severity_1274_, lean_object* v_isSilent_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
uint8_t v_severity_boxed_1281_; uint8_t v_isSilent_boxed_1282_; lean_object* v_res_1283_; 
v_severity_boxed_1281_ = lean_unbox(v_severity_1274_);
v_isSilent_boxed_1282_ = lean_unbox(v_isSilent_1275_);
v_res_1283_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49(v_msgData_1273_, v_severity_boxed_1281_, v_isSilent_boxed_1282_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47(lean_object* v_msgData_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_){
_start:
{
uint8_t v___x_1290_; uint8_t v___x_1291_; lean_object* v___x_1292_; 
v___x_1290_ = 1;
v___x_1291_ = 0;
v___x_1292_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49(v_msgData_1284_, v___x_1290_, v___x_1291_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47___boxed(lean_object* v_msgData_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_){
_start:
{
lean_object* v_res_1299_; 
v_res_1299_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47(v_msgData_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
lean_dec(v___y_1297_);
lean_dec_ref(v___y_1296_);
lean_dec(v___y_1295_);
lean_dec_ref(v___y_1294_);
return v_res_1299_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1(void){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1301_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__0));
v___x_1302_ = l_Lean_stringToMessageData(v___x_1301_);
return v___x_1302_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3(void){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__2));
v___x_1305_ = l_Lean_stringToMessageData(v___x_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43(lean_object* v_id_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
lean_object* v___x_1312_; lean_object* v_env_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v_a_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1336_; 
v___x_1312_ = lean_st_ref_get(v___y_1310_);
v_env_1313_ = lean_ctor_get(v___x_1312_, 0);
lean_inc_ref(v_env_1313_);
lean_dec(v___x_1312_);
v___x_1314_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1315_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg(v___x_1314_, v___y_1309_);
v_a_1316_ = lean_ctor_get(v___x_1315_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v___x_1315_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1318_ = v___x_1315_;
v_isShared_1319_ = v_isSharedCheck_1336_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_a_1316_);
lean_dec(v___x_1315_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1336_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
uint8_t v_isExporting_1325_; 
v_isExporting_1325_ = lean_ctor_get_uint8(v_env_1313_, sizeof(void*)*13);
lean_dec_ref(v_env_1313_);
if (v_isExporting_1325_ == 0)
{
lean_dec(v_a_1316_);
lean_dec(v_id_1306_);
goto v___jp_1320_;
}
else
{
lean_object* v_val_1326_; uint8_t v___x_1327_; 
v_val_1326_ = lean_ctor_get(v_a_1316_, 0);
lean_inc(v_val_1326_);
lean_dec(v_a_1316_);
v___x_1327_ = l_Lean_isPrivateName(v_id_1306_);
if (v___x_1327_ == 0)
{
lean_dec(v_val_1326_);
lean_dec(v_id_1306_);
goto v___jp_1320_;
}
else
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_unbox(v_val_1326_);
lean_dec(v_val_1326_);
if (v___x_1328_ == 0)
{
lean_dec(v_id_1306_);
goto v___jp_1320_;
}
else
{
lean_object* v___x_1329_; uint8_t v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
lean_del_object(v___x_1318_);
v___x_1329_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1);
v___x_1330_ = 0;
v___x_1331_ = l_Lean_MessageData_ofConstName(v_id_1306_, v___x_1330_);
v___x_1332_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1329_);
lean_ctor_set(v___x_1332_, 1, v___x_1331_);
v___x_1333_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3);
v___x_1334_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1332_);
lean_ctor_set(v___x_1334_, 1, v___x_1333_);
v___x_1335_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47(v___x_1334_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_);
return v___x_1335_;
}
}
}
v___jp_1320_:
{
lean_object* v___x_1321_; lean_object* v___x_1323_; 
v___x_1321_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__47_spec__49_spec__51___closed__0));
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 0, v___x_1321_);
v___x_1323_ = v___x_1318_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___boxed(lean_object* v_id_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
lean_object* v_res_1343_; 
v_res_1343_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43(v_id_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34(lean_object* v_x_1344_){
_start:
{
if (lean_obj_tag(v_x_1344_) == 0)
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_box(0);
return v___x_1345_;
}
else
{
lean_object* v_head_1346_; lean_object* v_tail_1347_; lean_object* v_fst_1348_; uint8_t v___x_1349_; 
v_head_1346_ = lean_ctor_get(v_x_1344_, 0);
v_tail_1347_ = lean_ctor_get(v_x_1344_, 1);
v_fst_1348_ = lean_ctor_get(v_head_1346_, 0);
v___x_1349_ = l_Lean_isPrivateName(v_fst_1348_);
if (v___x_1349_ == 0)
{
v_x_1344_ = v_tail_1347_;
goto _start;
}
else
{
lean_object* v___x_1351_; 
lean_inc(v_head_1346_);
v___x_1351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1351_, 0, v_head_1346_);
return v___x_1351_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34___boxed(lean_object* v_x_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34(v_x_1352_);
lean_dec(v_x_1352_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37(lean_object* v_id_1354_, uint8_t v_enableLog_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v___x_1361_; lean_object* v_toCold_1362_; lean_object* v_env_1363_; lean_object* v_currNamespace_1364_; lean_object* v_openDecls_1365_; lean_object* v___x_1366_; lean_object* v_res_1367_; lean_object* v___x_1371_; 
v___x_1361_ = lean_st_ref_get(v___y_1359_);
v_toCold_1362_ = lean_ctor_get(v___y_1358_, 0);
v_env_1363_ = lean_ctor_get(v___x_1361_, 0);
lean_inc_ref(v_env_1363_);
lean_dec(v___x_1361_);
v_currNamespace_1364_ = lean_ctor_get(v_toCold_1362_, 4);
v_openDecls_1365_ = lean_ctor_get(v_toCold_1362_, 5);
v___x_1366_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1358_);
lean_inc(v_openDecls_1365_);
lean_inc(v_currNamespace_1364_);
v_res_1367_ = l_Lean_ResolveName_resolveGlobalName(v_env_1363_, v___x_1366_, v_currNamespace_1364_, v_openDecls_1365_, v_id_1354_);
lean_dec_ref(v___x_1366_);
v___x_1371_ = lean_st_ref_get(v___y_1359_);
if (v_enableLog_1355_ == 0)
{
lean_dec(v___x_1371_);
goto v___jp_1368_;
}
else
{
lean_object* v_env_1372_; uint8_t v_isExporting_1373_; 
v_env_1372_ = lean_ctor_get(v___x_1371_, 0);
lean_inc_ref(v_env_1372_);
lean_dec(v___x_1371_);
v_isExporting_1373_ = lean_ctor_get_uint8(v_env_1372_, sizeof(void*)*13);
lean_dec_ref(v_env_1372_);
if (v_isExporting_1373_ == 0)
{
goto v___jp_1368_;
}
else
{
lean_object* v___x_1374_; 
v___x_1374_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34(v_res_1367_);
if (lean_obj_tag(v___x_1374_) == 1)
{
lean_object* v_val_1375_; lean_object* v_fst_1376_; lean_object* v___x_1377_; 
v_val_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_val_1375_);
lean_dec_ref_known(v___x_1374_, 1);
v_fst_1376_ = lean_ctor_get(v_val_1375_, 0);
lean_inc(v_fst_1376_);
lean_dec(v_val_1375_);
v___x_1377_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43(v_fst_1376_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
if (lean_obj_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1386_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1380_ = v___x_1377_;
v_isShared_1381_ = v_isSharedCheck_1386_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_a_1378_);
lean_dec(v___x_1377_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1386_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
if (lean_obj_tag(v_a_1378_) == 0)
{
lean_object* v___x_1382_; lean_object* v___x_1384_; 
lean_dec(v_res_1367_);
v___x_1382_ = lean_box(0);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 0, v___x_1382_);
v___x_1384_ = v___x_1380_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___x_1382_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
else
{
lean_dec_ref_known(v_a_1378_, 1);
lean_del_object(v___x_1380_);
goto v___jp_1368_;
}
}
}
else
{
lean_object* v_a_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1394_; 
lean_dec(v_res_1367_);
v_a_1387_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1389_ = v___x_1377_;
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_a_1387_);
lean_dec(v___x_1377_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1392_; 
if (v_isShared_1390_ == 0)
{
v___x_1392_ = v___x_1389_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_a_1387_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
return v___x_1392_;
}
}
}
}
else
{
lean_dec(v___x_1374_);
goto v___jp_1368_;
}
}
}
v___jp_1368_:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1369_, 0, v_res_1367_);
v___x_1370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
return v___x_1370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37___boxed(lean_object* v_id_1395_, lean_object* v_enableLog_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
uint8_t v_enableLog_boxed_1402_; lean_object* v_res_1403_; 
v_enableLog_boxed_1402_ = lean_unbox(v_enableLog_1396_);
v_res_1403_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37(v_id_1395_, v_enableLog_boxed_1402_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0(lean_object* v___x_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1404_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0___boxed(lean_object* v___x_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___lam__0(v___x_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
lean_dec(v___y_1413_);
lean_dec_ref(v___y_1412_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28(lean_object* v_n_u2080_1422_, lean_object* v_filter_1423_, lean_object* v_view_x3f_1424_, lean_object* v_n_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
lean_object* v___y_1435_; lean_object* v___y_1436_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1501_; 
if (lean_obj_tag(v_view_x3f_1424_) == 1)
{
lean_object* v_val_1528_; lean_object* v_imported_1529_; lean_object* v_ctx_1530_; lean_object* v_scopes_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1539_; 
v_val_1528_ = lean_ctor_get(v_view_x3f_1424_, 0);
lean_inc(v_val_1528_);
lean_dec_ref_known(v_view_x3f_1424_, 1);
v_imported_1529_ = lean_ctor_get(v_val_1528_, 1);
v_ctx_1530_ = lean_ctor_get(v_val_1528_, 2);
v_scopes_1531_ = lean_ctor_get(v_val_1528_, 3);
v_isSharedCheck_1539_ = !lean_is_exclusive(v_val_1528_);
if (v_isSharedCheck_1539_ == 0)
{
lean_object* v_unused_1540_; 
v_unused_1540_ = lean_ctor_get(v_val_1528_, 0);
lean_dec(v_unused_1540_);
v___x_1533_ = v_val_1528_;
v_isShared_1534_ = v_isSharedCheck_1539_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_scopes_1531_);
lean_inc(v_ctx_1530_);
lean_inc(v_imported_1529_);
lean_dec(v_val_1528_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1539_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
lean_object* v___x_1536_; 
if (v_isShared_1534_ == 0)
{
lean_ctor_set(v___x_1533_, 0, v_n_1425_);
v___x_1536_ = v___x_1533_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_n_1425_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v_imported_1529_);
lean_ctor_set(v_reuseFailAlloc_1538_, 2, v_ctx_1530_);
lean_ctor_set(v_reuseFailAlloc_1538_, 3, v_scopes_1531_);
v___x_1536_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
lean_object* v___x_1537_; 
v___x_1537_ = l_Lean_MacroScopesView_review(v___x_1536_);
v___y_1501_ = v___x_1537_;
goto v___jp_1500_;
}
}
}
else
{
lean_dec(v_view_x3f_1424_);
v___y_1501_ = v_n_1425_;
goto v___jp_1500_;
}
v___jp_1431_:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = lean_box(0);
v___x_1433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
return v___x_1433_;
}
v___jp_1434_:
{
lean_object* v___x_1437_; 
lean_inc_ref(v___y_1436_);
lean_inc(v___y_1429_);
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1427_);
lean_inc_ref(v___y_1426_);
v___x_1437_ = lean_apply_5(v___y_1436_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, lean_box(0));
if (lean_obj_tag(v___x_1437_) == 0)
{
lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1457_; 
v_a_1438_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1440_ = v___x_1437_;
v_isShared_1441_ = v_isSharedCheck_1457_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1437_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1457_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
if (lean_obj_tag(v_a_1438_) == 0)
{
lean_object* v___x_1442_; lean_object* v___x_1444_; 
lean_dec(v___y_1435_);
v___x_1442_ = lean_box(0);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 0, v___x_1442_);
v___x_1444_ = v___x_1440_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1442_);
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
lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1455_; 
v_isSharedCheck_1455_ = !lean_is_exclusive(v_a_1438_);
if (v_isSharedCheck_1455_ == 0)
{
lean_object* v_unused_1456_; 
v_unused_1456_ = lean_ctor_get(v_a_1438_, 0);
lean_dec(v_unused_1456_);
v___x_1447_ = v_a_1438_;
v_isShared_1448_ = v_isSharedCheck_1455_;
goto v_resetjp_1446_;
}
else
{
lean_dec(v_a_1438_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1455_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 0, v___y_1435_);
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v___y_1435_);
v___x_1450_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
lean_object* v___x_1452_; 
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 0, v___x_1450_);
v___x_1452_ = v___x_1440_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v___x_1450_);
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
else
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_dec(v___y_1435_);
v_a_1458_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1460_ = v___x_1437_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1437_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
}
v___jp_1466_:
{
lean_object* v___x_1469_; 
lean_inc_ref(v___y_1468_);
lean_inc(v___y_1429_);
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1427_);
lean_inc_ref(v___y_1426_);
v___x_1469_ = lean_apply_5(v___y_1468_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, lean_box(0));
if (lean_obj_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1491_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1491_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1472_ = v___x_1469_;
v_isShared_1473_ = v_isSharedCheck_1491_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_a_1470_);
lean_dec(v___x_1469_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1491_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
if (lean_obj_tag(v_a_1470_) == 0)
{
lean_object* v___x_1474_; lean_object* v___x_1476_; 
lean_dec(v___y_1467_);
lean_dec_ref(v_filter_1423_);
v___x_1474_ = lean_box(0);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v___x_1474_);
v___x_1476_ = v___x_1472_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1474_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
else
{
lean_object* v___x_1478_; 
lean_dec_ref_known(v_a_1470_, 1);
lean_del_object(v___x_1472_);
lean_inc(v___y_1429_);
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1427_);
lean_inc_ref(v___y_1426_);
lean_inc(v___y_1467_);
v___x_1478_ = lean_apply_6(v_filter_1423_, v___y_1467_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, lean_box(0));
if (lean_obj_tag(v___x_1478_) == 0)
{
lean_object* v_a_1479_; uint8_t v___x_1480_; 
v_a_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc(v_a_1479_);
lean_dec_ref_known(v___x_1478_, 1);
v___x_1480_ = lean_unbox(v_a_1479_);
lean_dec(v_a_1479_);
if (v___x_1480_ == 0)
{
lean_object* v___f_1481_; 
v___f_1481_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__0));
v___y_1435_ = v___y_1467_;
v___y_1436_ = v___f_1481_;
goto v___jp_1434_;
}
else
{
lean_object* v___f_1482_; 
v___f_1482_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__1));
v___y_1435_ = v___y_1467_;
v___y_1436_ = v___f_1482_;
goto v___jp_1434_;
}
}
else
{
lean_object* v_a_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1490_; 
lean_dec(v___y_1467_);
v_a_1483_ = lean_ctor_get(v___x_1478_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v___x_1478_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1485_ = v___x_1478_;
v_isShared_1486_ = v_isSharedCheck_1490_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_a_1483_);
lean_dec(v___x_1478_);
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
else
{
lean_object* v_a_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1499_; 
lean_dec(v___y_1467_);
lean_dec_ref(v_filter_1423_);
v_a_1492_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1494_ = v___x_1469_;
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_a_1492_);
lean_dec(v___x_1469_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1499_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1497_; 
if (v_isShared_1495_ == 0)
{
v___x_1497_ = v___x_1494_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_a_1492_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
}
v___jp_1500_:
{
uint8_t v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = 0;
lean_inc(v___y_1501_);
v___x_1503_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37(v___y_1501_, v___x_1502_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
if (lean_obj_tag(v___x_1503_) == 0)
{
lean_object* v_a_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1519_; 
v_a_1504_ = lean_ctor_get(v___x_1503_, 0);
v_isSharedCheck_1519_ = !lean_is_exclusive(v___x_1503_);
if (v_isSharedCheck_1519_ == 0)
{
v___x_1506_ = v___x_1503_;
v_isShared_1507_ = v_isSharedCheck_1519_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_a_1504_);
lean_dec(v___x_1503_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1519_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
if (lean_obj_tag(v_a_1504_) == 0)
{
lean_object* v___x_1508_; lean_object* v___x_1510_; 
lean_dec(v___y_1501_);
lean_dec_ref(v_filter_1423_);
v___x_1508_ = lean_box(0);
if (v_isShared_1507_ == 0)
{
lean_ctor_set(v___x_1506_, 0, v___x_1508_);
v___x_1510_ = v___x_1506_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1508_);
v___x_1510_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
return v___x_1510_;
}
}
else
{
lean_object* v_val_1512_; 
lean_del_object(v___x_1506_);
v_val_1512_ = lean_ctor_get(v_a_1504_, 0);
lean_inc(v_val_1512_);
lean_dec_ref_known(v_a_1504_, 1);
if (lean_obj_tag(v_val_1512_) == 1)
{
lean_object* v_head_1513_; lean_object* v_tail_1514_; 
v_head_1513_ = lean_ctor_get(v_val_1512_, 0);
lean_inc(v_head_1513_);
v_tail_1514_ = lean_ctor_get(v_val_1512_, 1);
lean_inc(v_tail_1514_);
lean_dec_ref_known(v_val_1512_, 2);
if (lean_obj_tag(v_tail_1514_) == 0)
{
lean_object* v_fst_1515_; uint8_t v___x_1516_; 
v_fst_1515_ = lean_ctor_get(v_head_1513_, 0);
lean_inc(v_fst_1515_);
lean_dec(v_head_1513_);
v___x_1516_ = lean_name_eq(v_fst_1515_, v_n_u2080_1422_);
lean_dec(v_fst_1515_);
if (v___x_1516_ == 0)
{
lean_object* v___f_1517_; 
v___f_1517_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__0));
v___y_1467_ = v___y_1501_;
v___y_1468_ = v___f_1517_;
goto v___jp_1466_;
}
else
{
lean_object* v___f_1518_; 
v___f_1518_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__1));
v___y_1467_ = v___y_1501_;
v___y_1468_ = v___f_1518_;
goto v___jp_1466_;
}
}
else
{
lean_dec(v_tail_1514_);
lean_dec(v_head_1513_);
lean_dec(v___y_1501_);
lean_dec_ref(v_filter_1423_);
goto v___jp_1431_;
}
}
else
{
lean_dec(v_val_1512_);
lean_dec(v___y_1501_);
lean_dec_ref(v_filter_1423_);
goto v___jp_1431_;
}
}
}
}
else
{
lean_object* v_a_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1527_; 
lean_dec(v___y_1501_);
lean_dec_ref(v_filter_1423_);
v_a_1520_ = lean_ctor_get(v___x_1503_, 0);
v_isSharedCheck_1527_ = !lean_is_exclusive(v___x_1503_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1522_ = v___x_1503_;
v_isShared_1523_ = v_isSharedCheck_1527_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_a_1520_);
lean_dec(v___x_1503_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1527_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1525_; 
if (v_isShared_1523_ == 0)
{
v___x_1525_ = v___x_1522_;
goto v_reusejp_1524_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_a_1520_);
v___x_1525_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1524_;
}
v_reusejp_1524_:
{
return v___x_1525_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___boxed(lean_object* v_n_u2080_1541_, lean_object* v_filter_1542_, lean_object* v_view_x3f_1543_, lean_object* v_n_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28(v_n_u2080_1541_, v_filter_1542_, v_view_x3f_1543_, v_n_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
lean_dec(v_n_u2080_1541_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg(lean_object* v_n_u2080_1551_, lean_object* v_filter_1552_, lean_object* v_view_x3f_1553_, lean_object* v_a_1554_, lean_object* v_b_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v___x_1561_; lean_object* v_it_1563_; lean_object* v_out_1564_; lean_object* v___x_1604_; 
v___x_1561_ = lean_box(0);
v___x_1604_ = lean_box(0);
switch(lean_obj_tag(v_a_1554_))
{
case 0:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
lean_dec(v_view_x3f_1553_);
lean_dec_ref(v_filter_1552_);
v___x_1605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1605_, 0, v_b_1555_);
v___x_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
return v___x_1606_;
}
case 1:
{
lean_object* v_pre_1607_; lean_object* v_str_1608_; lean_object* v___x_1609_; 
v_pre_1607_ = lean_ctor_get(v_a_1554_, 0);
lean_inc(v_pre_1607_);
v_str_1608_ = lean_ctor_get(v_a_1554_, 1);
lean_inc_ref(v_str_1608_);
lean_dec_ref_known(v_a_1554_, 2);
v___x_1609_ = l_Lean_Name_str___override(v___x_1604_, v_str_1608_);
v_it_1563_ = v_pre_1607_;
v_out_1564_ = v___x_1609_;
goto v___jp_1562_;
}
default: 
{
lean_object* v_pre_1610_; lean_object* v_i_1611_; lean_object* v___x_1612_; 
v_pre_1610_ = lean_ctor_get(v_a_1554_, 0);
lean_inc(v_pre_1610_);
v_i_1611_ = lean_ctor_get(v_a_1554_, 1);
lean_inc(v_i_1611_);
lean_dec_ref_known(v_a_1554_, 2);
v___x_1612_ = l_Lean_Name_num___override(v___x_1604_, v_i_1611_);
v_it_1563_ = v_pre_1610_;
v_out_1564_ = v___x_1612_;
goto v___jp_1562_;
}
}
v___jp_1562_:
{
lean_object* v_snd_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1602_; 
v_snd_1565_ = lean_ctor_get(v_b_1555_, 1);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_b_1555_);
if (v_isSharedCheck_1602_ == 0)
{
lean_object* v_unused_1603_; 
v_unused_1603_ = lean_ctor_get(v_b_1555_, 0);
lean_dec(v_unused_1603_);
v___x_1567_ = v_b_1555_;
v_isShared_1568_ = v_isSharedCheck_1602_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_snd_1565_);
lean_dec(v_b_1555_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1602_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1569_ = l_Lean_Name_appendCore(v_out_1564_, v_snd_1565_);
lean_dec(v_out_1564_);
lean_inc(v___x_1569_);
lean_inc(v_view_x3f_1553_);
lean_inc_ref(v_filter_1552_);
v___x_1570_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28(v_n_u2080_1551_, v_filter_1552_, v_view_x3f_1553_, v___x_1569_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
if (lean_obj_tag(v___x_1570_) == 0)
{
lean_object* v_a_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1593_; 
v_a_1571_ = lean_ctor_get(v___x_1570_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v___x_1570_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1573_ = v___x_1570_;
v_isShared_1574_ = v_isSharedCheck_1593_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_a_1571_);
lean_dec(v___x_1570_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1593_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
if (lean_obj_tag(v_a_1571_) == 0)
{
lean_object* v___x_1576_; 
lean_del_object(v___x_1573_);
if (v_isShared_1568_ == 0)
{
lean_ctor_set(v___x_1567_, 1, v___x_1569_);
lean_ctor_set(v___x_1567_, 0, v___x_1561_);
v___x_1576_ = v___x_1567_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v___x_1561_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v___x_1569_);
v___x_1576_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
v_a_1554_ = v_it_1563_;
v_b_1555_ = v___x_1576_;
goto _start;
}
}
else
{
lean_object* v___x_1580_; 
lean_dec(v_it_1563_);
lean_dec(v_view_x3f_1553_);
lean_dec_ref(v_filter_1552_);
lean_inc_ref(v_a_1571_);
if (v_isShared_1568_ == 0)
{
lean_ctor_set(v___x_1567_, 1, v___x_1569_);
lean_ctor_set(v___x_1567_, 0, v_a_1571_);
v___x_1580_ = v___x_1567_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_a_1571_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v___x_1569_);
v___x_1580_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1590_; 
v_isSharedCheck_1590_ = !lean_is_exclusive(v_a_1571_);
if (v_isSharedCheck_1590_ == 0)
{
lean_object* v_unused_1591_; 
v_unused_1591_ = lean_ctor_get(v_a_1571_, 0);
lean_dec(v_unused_1591_);
v___x_1582_ = v_a_1571_;
v_isShared_1583_ = v_isSharedCheck_1590_;
goto v_resetjp_1581_;
}
else
{
lean_dec(v_a_1571_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1590_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1585_; 
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 0, v___x_1580_);
v___x_1585_ = v___x_1582_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1580_);
v___x_1585_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1587_; 
if (v_isShared_1574_ == 0)
{
lean_ctor_set(v___x_1573_, 0, v___x_1585_);
v___x_1587_ = v___x_1573_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v___x_1585_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1601_; 
lean_dec(v___x_1569_);
lean_del_object(v___x_1567_);
lean_dec(v_it_1563_);
lean_dec(v_view_x3f_1553_);
lean_dec_ref(v_filter_1552_);
v_a_1594_ = lean_ctor_get(v___x_1570_, 0);
v_isSharedCheck_1601_ = !lean_is_exclusive(v___x_1570_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1596_ = v___x_1570_;
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v___x_1570_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1599_; 
if (v_isShared_1597_ == 0)
{
v___x_1599_ = v___x_1596_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_a_1594_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg___boxed(lean_object* v_n_u2080_1613_, lean_object* v_filter_1614_, lean_object* v_view_x3f_1615_, lean_object* v_a_1616_, lean_object* v_b_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_){
_start:
{
lean_object* v_res_1623_; 
v_res_1623_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg(v_n_u2080_1613_, v_filter_1614_, v_view_x3f_1615_, v_a_1616_, v_b_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_);
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
lean_dec(v_n_u2080_1613_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object* v_n_u2080_1627_, lean_object* v_filter_1628_, lean_object* v_view_x3f_1629_, lean_object* v_n_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v___y_1637_; uint8_t v___x_1682_; 
v___x_1682_ = l_Lean_Name_hasMacroScopes(v_n_1630_);
if (v___x_1682_ == 0)
{
lean_object* v___f_1683_; 
v___f_1683_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__1));
v___y_1637_ = v___f_1683_;
goto v___jp_1636_;
}
else
{
lean_object* v___f_1684_; 
v___f_1684_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28___closed__0));
v___y_1637_ = v___f_1684_;
goto v___jp_1636_;
}
v___jp_1636_:
{
lean_object* v___x_1638_; 
lean_inc_ref(v___y_1637_);
lean_inc(v___y_1634_);
lean_inc_ref(v___y_1633_);
lean_inc(v___y_1632_);
lean_inc_ref(v___y_1631_);
v___x_1638_ = lean_apply_5(v___y_1637_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, lean_box(0));
if (lean_obj_tag(v___x_1638_) == 0)
{
lean_object* v_a_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1673_; 
v_a_1639_ = lean_ctor_get(v___x_1638_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1641_ = v___x_1638_;
v_isShared_1642_ = v_isSharedCheck_1673_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_a_1639_);
lean_dec(v___x_1638_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1673_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
if (lean_obj_tag(v_a_1639_) == 0)
{
lean_object* v___x_1643_; lean_object* v___x_1645_; 
lean_dec(v_n_1630_);
lean_dec(v_view_x3f_1629_);
lean_dec_ref(v_filter_1628_);
v___x_1643_ = lean_box(0);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 0, v___x_1643_);
v___x_1645_ = v___x_1641_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v___x_1643_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
else
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; 
lean_dec_ref_known(v_a_1639_, 1);
lean_del_object(v___x_1641_);
v___x_1647_ = l_Lean_privateToUserName(v_n_1630_);
v___x_1648_ = l_Lean_Name_revIter(v___x_1647_);
lean_dec(v___x_1647_);
v___x_1649_ = lean_box(0);
v___x_1650_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___x_1651_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg(v_n_u2080_1627_, v_filter_1628_, v_view_x3f_1629_, v___x_1648_, v___x_1650_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
if (lean_obj_tag(v___x_1651_) == 0)
{
lean_object* v_a_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1664_; 
v_a_1652_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1654_ = v___x_1651_;
v_isShared_1655_ = v_isSharedCheck_1664_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_a_1652_);
lean_dec(v___x_1651_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1664_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
if (lean_obj_tag(v_a_1652_) == 0)
{
lean_object* v___x_1657_; 
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v___x_1649_);
v___x_1657_ = v___x_1654_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v___x_1649_);
v___x_1657_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
return v___x_1657_;
}
}
else
{
lean_object* v_val_1659_; lean_object* v_fst_1660_; lean_object* v___x_1662_; 
v_val_1659_ = lean_ctor_get(v_a_1652_, 0);
lean_inc(v_val_1659_);
lean_dec_ref_known(v_a_1652_, 1);
v_fst_1660_ = lean_ctor_get(v_val_1659_, 0);
lean_inc(v_fst_1660_);
lean_dec(v_val_1659_);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v_fst_1660_);
v___x_1662_ = v___x_1654_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_fst_1660_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
else
{
lean_object* v_a_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
v_a_1665_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1667_ = v___x_1651_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_a_1665_);
lean_dec(v___x_1651_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_a_1665_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
}
}
else
{
lean_object* v_a_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1681_; 
lean_dec(v_n_1630_);
lean_dec(v_view_x3f_1629_);
lean_dec_ref(v_filter_1628_);
v_a_1674_ = lean_ctor_get(v___x_1638_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1676_ = v___x_1638_;
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_a_1674_);
lean_dec(v___x_1638_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1679_; 
if (v_isShared_1677_ == 0)
{
v___x_1679_ = v___x_1676_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_a_1674_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object* v_n_u2080_1685_, lean_object* v_filter_1686_, lean_object* v_view_x3f_1687_, lean_object* v_n_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1685_, v_filter_1686_, v_view_x3f_1687_, v_n_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec_ref(v___y_1689_);
lean_dec(v_n_u2080_1685_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__26(lean_object* v_n_u2080_1695_, lean_object* v_filter_1696_, lean_object* v_as_1697_, lean_object* v_i_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_){
_start:
{
lean_object* v___x_1704_; uint8_t v___x_1705_; 
v___x_1704_ = lean_array_get_size(v_as_1697_);
v___x_1705_ = lean_nat_dec_lt(v_i_1698_, v___x_1704_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
lean_dec(v_i_1698_);
lean_dec_ref(v_filter_1696_);
v___x_1706_ = lean_box(0);
v___x_1707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1706_);
return v___x_1707_;
}
else
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1708_ = lean_box(0);
v___x_1709_ = lean_array_fget_borrowed(v_as_1697_, v_i_1698_);
lean_inc(v___x_1709_);
lean_inc_ref(v_filter_1696_);
v___x_1710_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1695_, v_filter_1696_, v___x_1708_, v___x_1709_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
if (lean_obj_tag(v___x_1710_) == 0)
{
lean_object* v_a_1711_; 
v_a_1711_ = lean_ctor_get(v___x_1710_, 0);
if (lean_obj_tag(v_a_1711_) == 0)
{
lean_object* v___x_1712_; lean_object* v___x_1713_; 
lean_dec_ref_known(v___x_1710_, 1);
v___x_1712_ = lean_unsigned_to_nat(1u);
v___x_1713_ = lean_nat_add(v_i_1698_, v___x_1712_);
lean_dec(v_i_1698_);
v_i_1698_ = v___x_1713_;
goto _start;
}
else
{
lean_dec(v_i_1698_);
lean_dec_ref(v_filter_1696_);
return v___x_1710_;
}
}
else
{
lean_dec(v_i_1698_);
lean_dec_ref(v_filter_1696_);
return v___x_1710_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__26___boxed(lean_object* v_n_u2080_1715_, lean_object* v_filter_1716_, lean_object* v_as_1717_, lean_object* v_i_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__26(v_n_u2080_1715_, v_filter_1716_, v_as_1717_, v_i_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
lean_dec_ref(v_as_1717_);
lean_dec(v_n_u2080_1715_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__27(lean_object* v_n_u2081_1725_, lean_object* v_as_1726_, size_t v_i_1727_, size_t v_stop_1728_, lean_object* v_b_1729_){
_start:
{
lean_object* v___y_1731_; uint8_t v___x_1735_; 
v___x_1735_ = lean_usize_dec_eq(v_i_1727_, v_stop_1728_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1736_ = lean_array_uget_borrowed(v_as_1726_, v_i_1727_);
v___x_1737_ = l_Lean_Name_getPrefix(v___x_1736_);
v___x_1738_ = l_Lean_Name_getPrefix(v_n_u2081_1725_);
v___x_1739_ = l_Lean_Name_isPrefixOf(v___x_1737_, v___x_1738_);
lean_dec(v___x_1738_);
lean_dec(v___x_1737_);
if (v___x_1739_ == 0)
{
v___y_1731_ = v_b_1729_;
goto v___jp_1730_;
}
else
{
lean_object* v___x_1740_; 
lean_inc(v___x_1736_);
v___x_1740_ = lean_array_push(v_b_1729_, v___x_1736_);
v___y_1731_ = v___x_1740_;
goto v___jp_1730_;
}
}
else
{
return v_b_1729_;
}
v___jp_1730_:
{
size_t v___x_1732_; size_t v___x_1733_; 
v___x_1732_ = ((size_t)1ULL);
v___x_1733_ = lean_usize_add(v_i_1727_, v___x_1732_);
v_i_1727_ = v___x_1733_;
v_b_1729_ = v___y_1731_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__27___boxed(lean_object* v_n_u2081_1741_, lean_object* v_as_1742_, lean_object* v_i_1743_, lean_object* v_stop_1744_, lean_object* v_b_1745_){
_start:
{
size_t v_i_boxed_1746_; size_t v_stop_boxed_1747_; lean_object* v_res_1748_; 
v_i_boxed_1746_ = lean_unbox_usize(v_i_1743_);
lean_dec(v_i_1743_);
v_stop_boxed_1747_ = lean_unbox_usize(v_stop_1744_);
lean_dec(v_stop_1744_);
v_res_1748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__27(v_n_u2081_1741_, v_as_1742_, v_i_boxed_1746_, v_stop_boxed_1747_, v_b_1745_);
lean_dec_ref(v_as_1742_);
lean_dec(v_n_u2081_1741_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object* v_n_u2080_1751_, uint8_t v_fullNames_1752_, uint8_t v_allowHorizAliases_1753_, lean_object* v_filter_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_){
_start:
{
lean_object* v_view_1760_; lean_object* v_name_1761_; lean_object* v_n_u2081_1762_; 
lean_inc(v_n_u2080_1751_);
v_view_1760_ = l_Lean_extractMacroScopes(v_n_u2080_1751_);
v_name_1761_ = lean_ctor_get(v_view_1760_, 0);
lean_inc(v_name_1761_);
v_n_u2081_1762_ = l_Lean_privateToUserName(v_name_1761_);
if (v_fullNames_1752_ == 0)
{
lean_object* v___x_1763_; lean_object* v_aliases_1765_; lean_object* v_env_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
v___x_1763_ = lean_st_ref_get(v___y_1758_);
v_env_1780_ = lean_ctor_get(v___x_1763_, 0);
lean_inc_ref(v_env_1780_);
lean_dec(v___x_1763_);
lean_inc(v_n_u2080_1751_);
v___x_1781_ = l_Lean_getRevAliases(v_env_1780_, v_n_u2080_1751_);
v___x_1782_ = lean_array_mk(v___x_1781_);
if (v_allowHorizAliases_1753_ == 0)
{
lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; uint8_t v___x_1786_; 
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = lean_array_get_size(v___x_1782_);
v___x_1785_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_1786_ = lean_nat_dec_lt(v___x_1783_, v___x_1784_);
if (v___x_1786_ == 0)
{
lean_dec_ref(v___x_1782_);
v_aliases_1765_ = v___x_1785_;
goto v___jp_1764_;
}
else
{
size_t v___x_1787_; size_t v___x_1788_; lean_object* v___x_1789_; 
v___x_1787_ = ((size_t)0ULL);
v___x_1788_ = lean_usize_of_nat(v___x_1784_);
v___x_1789_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__27(v_n_u2081_1762_, v___x_1782_, v___x_1787_, v___x_1788_, v___x_1785_);
lean_dec_ref(v___x_1782_);
v_aliases_1765_ = v___x_1789_;
goto v___jp_1764_;
}
}
else
{
v_aliases_1765_ = v___x_1782_;
goto v___jp_1764_;
}
v___jp_1764_:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1766_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_filter_1754_);
v___x_1767_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__26(v_n_u2080_1751_, v_filter_1754_, v_aliases_1765_, v___x_1766_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
lean_dec_ref(v_aliases_1765_);
if (lean_obj_tag(v___x_1767_) == 0)
{
lean_object* v_a_1768_; 
v_a_1768_ = lean_ctor_get(v___x_1767_, 0);
if (lean_obj_tag(v_a_1768_) == 0)
{
lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1778_; 
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1778_ == 0)
{
lean_object* v_unused_1779_; 
v_unused_1779_ = lean_ctor_get(v___x_1767_, 0);
lean_dec(v_unused_1779_);
v___x_1770_ = v___x_1767_;
v_isShared_1771_ = v_isSharedCheck_1778_;
goto v_resetjp_1769_;
}
else
{
lean_dec(v___x_1767_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1778_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1773_; 
if (v_isShared_1771_ == 0)
{
lean_ctor_set_tag(v___x_1770_, 1);
lean_ctor_set(v___x_1770_, 0, v_view_1760_);
v___x_1773_ = v___x_1770_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_view_1760_);
v___x_1773_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1774_ = l_Lean_rootNamespace;
v___x_1775_ = l_Lean_Name_append(v___x_1774_, v_n_u2081_1762_);
v___x_1776_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1751_, v_filter_1754_, v___x_1773_, v___x_1775_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
lean_dec(v_n_u2080_1751_);
return v___x_1776_;
}
}
}
else
{
lean_dec(v_n_u2081_1762_);
lean_dec_ref(v_view_1760_);
lean_dec_ref(v_filter_1754_);
lean_dec(v_n_u2080_1751_);
return v___x_1767_;
}
}
else
{
lean_dec(v_n_u2081_1762_);
lean_dec_ref(v_view_1760_);
lean_dec_ref(v_filter_1754_);
lean_dec(v_n_u2080_1751_);
return v___x_1767_;
}
}
}
else
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1790_, 0, v_view_1760_);
lean_inc(v_n_u2081_1762_);
lean_inc_ref(v___x_1790_);
lean_inc_ref(v_filter_1754_);
v___x_1791_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28(v_n_u2080_1751_, v_filter_1754_, v___x_1790_, v_n_u2081_1762_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1791_) == 0)
{
lean_object* v_a_1792_; 
v_a_1792_ = lean_ctor_get(v___x_1791_, 0);
if (lean_obj_tag(v_a_1792_) == 0)
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
lean_dec_ref_known(v___x_1791_, 1);
v___x_1793_ = l_Lean_rootNamespace;
v___x_1794_ = l_Lean_Name_append(v___x_1793_, v_n_u2081_1762_);
v___x_1795_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28(v_n_u2080_1751_, v_filter_1754_, v___x_1790_, v___x_1794_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
lean_dec(v_n_u2080_1751_);
return v___x_1795_;
}
else
{
lean_dec_ref_known(v___x_1790_, 1);
lean_dec(v_n_u2081_1762_);
lean_dec_ref(v_filter_1754_);
lean_dec(v_n_u2080_1751_);
return v___x_1791_;
}
}
else
{
lean_dec_ref_known(v___x_1790_, 1);
lean_dec(v_n_u2081_1762_);
lean_dec_ref(v_filter_1754_);
lean_dec(v_n_u2080_1751_);
return v___x_1791_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___boxed(lean_object* v_n_u2080_1796_, lean_object* v_fullNames_1797_, lean_object* v_allowHorizAliases_1798_, lean_object* v_filter_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
uint8_t v_fullNames_boxed_1805_; uint8_t v_allowHorizAliases_boxed_1806_; lean_object* v_res_1807_; 
v_fullNames_boxed_1805_ = lean_unbox(v_fullNames_1797_);
v_allowHorizAliases_boxed_1806_ = lean_unbox(v_allowHorizAliases_1798_);
v_res_1807_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_1796_, v_fullNames_boxed_1805_, v_allowHorizAliases_boxed_1806_, v_filter_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
return v_res_1807_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__30(lean_object* v_snd_1808_, lean_object* v_x_1809_){
_start:
{
if (lean_obj_tag(v_x_1809_) == 0)
{
uint8_t v___x_1810_; 
v___x_1810_ = 0;
return v___x_1810_;
}
else
{
lean_object* v_head_1811_; lean_object* v_tail_1812_; lean_object* v_snd_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; uint8_t v___x_1816_; 
v_head_1811_ = lean_ctor_get(v_x_1809_, 0);
v_tail_1812_ = lean_ctor_get(v_x_1809_, 1);
v_snd_1813_ = lean_ctor_get(v_head_1811_, 1);
v___x_1814_ = l_List_lengthTR___redArg(v_snd_1813_);
v___x_1815_ = l_List_lengthTR___redArg(v_snd_1808_);
v___x_1816_ = lean_nat_dec_lt(v___x_1814_, v___x_1815_);
lean_dec(v___x_1815_);
lean_dec(v___x_1814_);
if (v___x_1816_ == 0)
{
v_x_1809_ = v_tail_1812_;
goto _start;
}
else
{
return v___x_1816_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__30___boxed(lean_object* v_snd_1818_, lean_object* v_x_1819_){
_start:
{
uint8_t v_res_1820_; lean_object* v_r_1821_; 
v_res_1820_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__30(v_snd_1818_, v_x_1819_);
lean_dec(v_x_1819_);
lean_dec(v_snd_1818_);
v_r_1821_ = lean_box(v_res_1820_);
return v_r_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg(lean_object* v_opt_1822_, lean_object* v___y_1823_){
_start:
{
lean_object* v___x_1825_; uint8_t v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1825_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1823_);
v___x_1826_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1825_, v_opt_1822_);
lean_dec_ref(v___x_1825_);
v___x_1827_ = lean_box(v___x_1826_);
v___x_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg___boxed(lean_object* v_opt_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg(v_opt_1829_, v___y_1830_);
lean_dec_ref(v___y_1830_);
lean_dec_ref(v_opt_1829_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47(lean_object* v_ref_1833_, lean_object* v_msgData_1834_, uint8_t v_severity_1835_, uint8_t v_isSilent_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
lean_object* v___y_1843_; uint8_t v___y_1844_; lean_object* v___y_1845_; lean_object* v___y_1846_; uint8_t v___y_1847_; lean_object* v___y_1848_; lean_object* v___y_1849_; lean_object* v_toCold_1850_; lean_object* v___y_1851_; lean_object* v___y_1880_; lean_object* v___y_1881_; uint8_t v___y_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; uint8_t v___y_1885_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1907_; uint8_t v___y_1908_; lean_object* v___y_1909_; uint8_t v___y_1910_; lean_object* v___y_1911_; uint8_t v___y_1912_; lean_object* v___y_1913_; uint8_t v___y_1917_; uint8_t v___y_1918_; uint8_t v___x_1928_; uint8_t v___y_1930_; uint8_t v___x_1936_; 
v___x_1928_ = 2;
v___x_1936_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1835_, v___x_1928_);
if (v___x_1936_ == 0)
{
v___y_1930_ = v___x_1936_;
goto v___jp_1929_;
}
else
{
uint8_t v___x_1937_; 
lean_inc_ref(v_msgData_1834_);
v___x_1937_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1834_);
if (v___x_1937_ == 0)
{
v___y_1930_ = v___x_1937_;
goto v___jp_1929_;
}
else
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
lean_dec_ref(v_msgData_1834_);
v___x_1938_ = lean_box(0);
v___x_1939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1938_);
return v___x_1939_;
}
}
v___jp_1842_:
{
lean_object* v_currNamespace_1852_; lean_object* v_openDecls_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v_env_1858_; lean_object* v_nextMacroScope_1859_; lean_object* v_ngen_1860_; lean_object* v_auxDeclNGen_1861_; lean_object* v_traceState_1862_; lean_object* v_cache_1863_; lean_object* v_recordedDeps_1864_; lean_object* v_messages_1865_; lean_object* v_infoState_1866_; lean_object* v_snapshotTasks_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1878_; 
v_currNamespace_1852_ = lean_ctor_get(v_toCold_1850_, 4);
v_openDecls_1853_ = lean_ctor_get(v_toCold_1850_, 5);
lean_inc(v_openDecls_1853_);
lean_inc(v_currNamespace_1852_);
v___x_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1854_, 0, v_currNamespace_1852_);
lean_ctor_set(v___x_1854_, 1, v_openDecls_1853_);
v___x_1855_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
lean_ctor_set(v___x_1855_, 1, v___y_1845_);
lean_inc_ref(v___y_1843_);
lean_inc_ref(v___y_1846_);
v___x_1856_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1856_, 0, v___y_1846_);
lean_ctor_set(v___x_1856_, 1, v___y_1848_);
lean_ctor_set(v___x_1856_, 2, v___y_1849_);
lean_ctor_set(v___x_1856_, 3, v___y_1843_);
lean_ctor_set(v___x_1856_, 4, v___x_1855_);
lean_ctor_set_uint8(v___x_1856_, sizeof(void*)*5, v___y_1847_);
lean_ctor_set_uint8(v___x_1856_, sizeof(void*)*5 + 1, v___y_1844_);
lean_ctor_set_uint8(v___x_1856_, sizeof(void*)*5 + 2, v_isSilent_1836_);
v___x_1857_ = lean_st_ref_take(v___y_1851_);
v_env_1858_ = lean_ctor_get(v___x_1857_, 0);
v_nextMacroScope_1859_ = lean_ctor_get(v___x_1857_, 1);
v_ngen_1860_ = lean_ctor_get(v___x_1857_, 2);
v_auxDeclNGen_1861_ = lean_ctor_get(v___x_1857_, 3);
v_traceState_1862_ = lean_ctor_get(v___x_1857_, 4);
v_cache_1863_ = lean_ctor_get(v___x_1857_, 5);
v_recordedDeps_1864_ = lean_ctor_get(v___x_1857_, 6);
v_messages_1865_ = lean_ctor_get(v___x_1857_, 7);
v_infoState_1866_ = lean_ctor_get(v___x_1857_, 8);
v_snapshotTasks_1867_ = lean_ctor_get(v___x_1857_, 9);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1857_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1869_ = v___x_1857_;
v_isShared_1870_ = v_isSharedCheck_1878_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_snapshotTasks_1867_);
lean_inc(v_infoState_1866_);
lean_inc(v_messages_1865_);
lean_inc(v_recordedDeps_1864_);
lean_inc(v_cache_1863_);
lean_inc(v_traceState_1862_);
lean_inc(v_auxDeclNGen_1861_);
lean_inc(v_ngen_1860_);
lean_inc(v_nextMacroScope_1859_);
lean_inc(v_env_1858_);
lean_dec(v___x_1857_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1878_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
v___x_1871_ = lean_box(0);
v___x_1872_ = l_Lean_MessageLog_add(v___x_1856_, v_messages_1865_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 7, v___x_1872_);
v___x_1874_ = v___x_1869_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_env_1858_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v_nextMacroScope_1859_);
lean_ctor_set(v_reuseFailAlloc_1877_, 2, v_ngen_1860_);
lean_ctor_set(v_reuseFailAlloc_1877_, 3, v_auxDeclNGen_1861_);
lean_ctor_set(v_reuseFailAlloc_1877_, 4, v_traceState_1862_);
lean_ctor_set(v_reuseFailAlloc_1877_, 5, v_cache_1863_);
lean_ctor_set(v_reuseFailAlloc_1877_, 6, v_recordedDeps_1864_);
lean_ctor_set(v_reuseFailAlloc_1877_, 7, v___x_1872_);
lean_ctor_set(v_reuseFailAlloc_1877_, 8, v_infoState_1866_);
lean_ctor_set(v_reuseFailAlloc_1877_, 9, v_snapshotTasks_1867_);
v___x_1874_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_st_ref_put(v___y_1851_, v___x_1874_);
v___x_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1871_);
return v___x_1876_;
}
}
}
v___jp_1879_:
{
lean_object* v_fileName_1888_; lean_object* v_fileMap_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1905_; 
v_fileName_1888_ = lean_ctor_get(v___y_1886_, 0);
v_fileMap_1889_ = lean_ctor_get(v___y_1886_, 1);
v___x_1890_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1834_);
v___x_1891_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47_spec__50(v___x_1890_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v_a_1892_ = lean_ctor_get(v___x_1891_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1891_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1894_ = v___x_1891_;
v_isShared_1895_ = v_isSharedCheck_1905_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1891_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1905_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; 
lean_inc_ref_n(v_fileMap_1889_, 2);
v___x_1896_ = l_Lean_FileMap_toPosition(v_fileMap_1889_, v___y_1883_);
lean_dec(v___y_1883_);
v___x_1897_ = l_Lean_FileMap_toPosition(v_fileMap_1889_, v___y_1887_);
lean_dec(v___y_1887_);
v___x_1898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1897_);
v___x_1899_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_1885_ == 0)
{
lean_del_object(v___x_1894_);
lean_dec_ref(v___y_1880_);
v___y_1843_ = v___x_1899_;
v___y_1844_ = v___y_1882_;
v___y_1845_ = v_a_1892_;
v___y_1846_ = v_fileName_1888_;
v___y_1847_ = v___y_1884_;
v___y_1848_ = v___x_1896_;
v___y_1849_ = v___x_1898_;
v_toCold_1850_ = v___y_1881_;
v___y_1851_ = v___y_1840_;
goto v___jp_1842_;
}
else
{
uint8_t v___x_1900_; 
lean_inc(v_a_1892_);
v___x_1900_ = l_Lean_MessageData_hasTag(v___y_1880_, v_a_1892_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; lean_object* v___x_1903_; 
lean_dec_ref_known(v___x_1898_, 1);
lean_dec_ref(v___x_1896_);
lean_dec(v_a_1892_);
v___x_1901_ = lean_box(0);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1901_);
v___x_1903_ = v___x_1894_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v___x_1901_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
else
{
lean_del_object(v___x_1894_);
v___y_1843_ = v___x_1899_;
v___y_1844_ = v___y_1882_;
v___y_1845_ = v_a_1892_;
v___y_1846_ = v_fileName_1888_;
v___y_1847_ = v___y_1884_;
v___y_1848_ = v___x_1896_;
v___y_1849_ = v___x_1898_;
v_toCold_1850_ = v___y_1881_;
v___y_1851_ = v___y_1840_;
goto v___jp_1842_;
}
}
}
}
v___jp_1906_:
{
lean_object* v___x_1914_; 
v___x_1914_ = l_Lean_Syntax_getTailPos_x3f(v___y_1911_, v___y_1912_);
lean_dec(v___y_1911_);
if (lean_obj_tag(v___x_1914_) == 0)
{
lean_inc(v___y_1913_);
v___y_1880_ = v___y_1907_;
v___y_1881_ = v___y_1909_;
v___y_1882_ = v___y_1910_;
v___y_1883_ = v___y_1913_;
v___y_1884_ = v___y_1912_;
v___y_1885_ = v___y_1908_;
v___y_1886_ = v___y_1909_;
v___y_1887_ = v___y_1913_;
goto v___jp_1879_;
}
else
{
lean_object* v_val_1915_; 
v_val_1915_ = lean_ctor_get(v___x_1914_, 0);
lean_inc(v_val_1915_);
lean_dec_ref_known(v___x_1914_, 1);
v___y_1880_ = v___y_1907_;
v___y_1881_ = v___y_1909_;
v___y_1882_ = v___y_1910_;
v___y_1883_ = v___y_1913_;
v___y_1884_ = v___y_1912_;
v___y_1885_ = v___y_1908_;
v___y_1886_ = v___y_1909_;
v___y_1887_ = v_val_1915_;
goto v___jp_1879_;
}
}
v___jp_1916_:
{
lean_object* v_toCold_1919_; lean_object* v_ref_1920_; uint8_t v_suppressElabErrors_1921_; lean_object* v___x_1922_; lean_object* v___f_1923_; lean_object* v_ref_1924_; lean_object* v___x_1925_; 
v_toCold_1919_ = lean_ctor_get(v___y_1839_, 0);
v_ref_1920_ = lean_ctor_get(v___y_1839_, 2);
v_suppressElabErrors_1921_ = lean_ctor_get_uint8(v___y_1839_, sizeof(void*)*3 + 2);
v___x_1922_ = lean_box(v_suppressElabErrors_1921_);
v___f_1923_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1923_, 0, v___x_1922_);
v_ref_1924_ = l_Lean_replaceRef(v_ref_1833_, v_ref_1920_);
v___x_1925_ = l_Lean_Syntax_getPos_x3f(v_ref_1924_, v___y_1917_);
if (lean_obj_tag(v___x_1925_) == 0)
{
lean_object* v___x_1926_; 
v___x_1926_ = lean_unsigned_to_nat(0u);
v___y_1907_ = v___f_1923_;
v___y_1908_ = v_suppressElabErrors_1921_;
v___y_1909_ = v_toCold_1919_;
v___y_1910_ = v___y_1918_;
v___y_1911_ = v_ref_1924_;
v___y_1912_ = v___y_1917_;
v___y_1913_ = v___x_1926_;
goto v___jp_1906_;
}
else
{
lean_object* v_val_1927_; 
v_val_1927_ = lean_ctor_get(v___x_1925_, 0);
lean_inc(v_val_1927_);
lean_dec_ref_known(v___x_1925_, 1);
v___y_1907_ = v___f_1923_;
v___y_1908_ = v_suppressElabErrors_1921_;
v___y_1909_ = v_toCold_1919_;
v___y_1910_ = v___y_1918_;
v___y_1911_ = v_ref_1924_;
v___y_1912_ = v___y_1917_;
v___y_1913_ = v_val_1927_;
goto v___jp_1906_;
}
}
v___jp_1929_:
{
uint8_t v___x_1931_; uint8_t v___x_1932_; 
v___x_1931_ = 1;
v___x_1932_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1835_, v___x_1931_);
if (v___x_1932_ == 0)
{
v___y_1917_ = v___y_1930_;
v___y_1918_ = v_severity_1835_;
goto v___jp_1916_;
}
else
{
lean_object* v___x_1933_; lean_object* v___x_1934_; uint8_t v___x_1935_; 
v___x_1933_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1839_);
v___x_1934_ = l_Lean_warningAsError;
v___x_1935_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1933_, v___x_1934_);
lean_dec_ref(v___x_1933_);
if (v___x_1935_ == 0)
{
v___y_1917_ = v___y_1930_;
v___y_1918_ = v_severity_1835_;
goto v___jp_1916_;
}
else
{
v___y_1917_ = v___y_1930_;
v___y_1918_ = v___x_1928_;
goto v___jp_1916_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47___boxed(lean_object* v_ref_1940_, lean_object* v_msgData_1941_, lean_object* v_severity_1942_, lean_object* v_isSilent_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
uint8_t v_severity_boxed_1949_; uint8_t v_isSilent_boxed_1950_; lean_object* v_res_1951_; 
v_severity_boxed_1949_ = lean_unbox(v_severity_1942_);
v_isSilent_boxed_1950_ = lean_unbox(v_isSilent_1943_);
v_res_1951_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47(v_ref_1940_, v_msgData_1941_, v_severity_boxed_1949_, v_isSilent_boxed_1950_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec(v_ref_1940_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45(lean_object* v_msgData_1952_, uint8_t v_severity_1953_, uint8_t v_isSilent_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v_ref_1960_; lean_object* v___x_1961_; 
v_ref_1960_ = lean_ctor_get(v___y_1957_, 2);
v___x_1961_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45_spec__47(v_ref_1960_, v_msgData_1952_, v_severity_1953_, v_isSilent_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45___boxed(lean_object* v_msgData_1962_, lean_object* v_severity_1963_, lean_object* v_isSilent_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_){
_start:
{
uint8_t v_severity_boxed_1970_; uint8_t v_isSilent_boxed_1971_; lean_object* v_res_1972_; 
v_severity_boxed_1970_ = lean_unbox(v_severity_1963_);
v_isSilent_boxed_1971_ = lean_unbox(v_isSilent_1964_);
v_res_1972_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45(v_msgData_1962_, v_severity_boxed_1970_, v_isSilent_boxed_1971_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41(lean_object* v_msgData_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_){
_start:
{
uint8_t v___x_1979_; uint8_t v___x_1980_; lean_object* v___x_1981_; 
v___x_1979_ = 1;
v___x_1980_ = 0;
v___x_1981_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41_spec__45(v_msgData_1973_, v___x_1979_, v___x_1980_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_);
return v___x_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41___boxed(lean_object* v_msgData_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
lean_object* v_res_1988_; 
v_res_1988_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41(v_msgData_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35(lean_object* v_id_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
lean_object* v___x_1995_; lean_object* v_env_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v_a_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2018_; 
v___x_1995_ = lean_st_ref_get(v___y_1993_);
v_env_1996_ = lean_ctor_get(v___x_1995_, 0);
lean_inc_ref(v_env_1996_);
lean_dec(v___x_1995_);
v___x_1997_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1998_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg(v___x_1997_, v___y_1992_);
v_a_1999_ = lean_ctor_get(v___x_1998_, 0);
v_isSharedCheck_2018_ = !lean_is_exclusive(v___x_1998_);
if (v_isSharedCheck_2018_ == 0)
{
v___x_2001_ = v___x_1998_;
v_isShared_2002_ = v_isSharedCheck_2018_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_a_1999_);
lean_dec(v___x_1998_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2018_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
uint8_t v_isExporting_2008_; 
v_isExporting_2008_ = lean_ctor_get_uint8(v_env_1996_, sizeof(void*)*13);
lean_dec_ref(v_env_1996_);
if (v_isExporting_2008_ == 0)
{
lean_dec(v_a_1999_);
lean_dec(v_id_1989_);
goto v___jp_2003_;
}
else
{
uint8_t v___x_2009_; 
v___x_2009_ = l_Lean_isPrivateName(v_id_1989_);
if (v___x_2009_ == 0)
{
lean_dec(v_a_1999_);
lean_dec(v_id_1989_);
goto v___jp_2003_;
}
else
{
uint8_t v___x_2010_; 
v___x_2010_ = lean_unbox(v_a_1999_);
lean_dec(v_a_1999_);
if (v___x_2010_ == 0)
{
lean_dec(v_id_1989_);
goto v___jp_2003_;
}
else
{
lean_object* v___x_2011_; uint8_t v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_del_object(v___x_2001_);
v___x_2011_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__1);
v___x_2012_ = 0;
v___x_2013_ = l_Lean_MessageData_ofConstName(v_id_1989_, v___x_2012_);
v___x_2014_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2011_);
lean_ctor_set(v___x_2014_, 1, v___x_2013_);
v___x_2015_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43___closed__3);
v___x_2016_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2014_);
lean_ctor_set(v___x_2016_, 1, v___x_2015_);
v___x_2017_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41(v___x_2016_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_);
return v___x_2017_;
}
}
}
v___jp_2003_:
{
lean_object* v___x_2004_; lean_object* v___x_2006_; 
v___x_2004_ = lean_box(0);
if (v_isShared_2002_ == 0)
{
lean_ctor_set(v___x_2001_, 0, v___x_2004_);
v___x_2006_ = v___x_2001_;
goto v_reusejp_2005_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v___x_2004_);
v___x_2006_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2005_;
}
v_reusejp_2005_:
{
return v___x_2006_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35___boxed(lean_object* v_id_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35(v_id_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29(lean_object* v_id_2026_, uint8_t v_enableLog_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_){
_start:
{
lean_object* v___x_2033_; lean_object* v_toCold_2034_; lean_object* v_env_2035_; lean_object* v_currNamespace_2036_; lean_object* v_openDecls_2037_; lean_object* v___x_2038_; lean_object* v_res_2039_; lean_object* v___x_2040_; 
v___x_2033_ = lean_st_ref_get(v___y_2031_);
v_toCold_2034_ = lean_ctor_get(v___y_2030_, 0);
v_env_2035_ = lean_ctor_get(v___x_2033_, 0);
lean_inc_ref(v_env_2035_);
lean_dec(v___x_2033_);
v_currNamespace_2036_ = lean_ctor_get(v_toCold_2034_, 4);
v_openDecls_2037_ = lean_ctor_get(v_toCold_2034_, 5);
v___x_2038_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2030_);
lean_inc(v_openDecls_2037_);
lean_inc(v_currNamespace_2036_);
v_res_2039_ = l_Lean_ResolveName_resolveGlobalName(v_env_2035_, v___x_2038_, v_currNamespace_2036_, v_openDecls_2037_, v_id_2026_);
lean_dec_ref(v___x_2038_);
v___x_2040_ = lean_st_ref_get(v___y_2031_);
if (v_enableLog_2027_ == 0)
{
lean_object* v___x_2041_; 
lean_dec(v___x_2040_);
v___x_2041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2041_, 0, v_res_2039_);
return v___x_2041_;
}
else
{
lean_object* v_env_2042_; uint8_t v_isExporting_2043_; 
v_env_2042_ = lean_ctor_get(v___x_2040_, 0);
lean_inc_ref(v_env_2042_);
lean_dec(v___x_2040_);
v_isExporting_2043_ = lean_ctor_get_uint8(v_env_2042_, sizeof(void*)*13);
lean_dec_ref(v_env_2042_);
if (v_isExporting_2043_ == 0)
{
lean_object* v___x_2044_; 
v___x_2044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2044_, 0, v_res_2039_);
return v___x_2044_;
}
else
{
lean_object* v___x_2045_; 
v___x_2045_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__34(v_res_2039_);
if (lean_obj_tag(v___x_2045_) == 1)
{
lean_object* v_val_2046_; lean_object* v_fst_2047_; lean_object* v___x_2048_; 
v_val_2046_ = lean_ctor_get(v___x_2045_, 0);
lean_inc(v_val_2046_);
lean_dec_ref_known(v___x_2045_, 1);
v_fst_2047_ = lean_ctor_get(v_val_2046_, 0);
lean_inc(v_fst_2047_);
lean_dec(v_val_2046_);
v___x_2048_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35(v_fst_2047_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_);
if (lean_obj_tag(v___x_2048_) == 0)
{
lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2055_; 
v_isSharedCheck_2055_ = !lean_is_exclusive(v___x_2048_);
if (v_isSharedCheck_2055_ == 0)
{
lean_object* v_unused_2056_; 
v_unused_2056_ = lean_ctor_get(v___x_2048_, 0);
lean_dec(v_unused_2056_);
v___x_2050_ = v___x_2048_;
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
else
{
lean_dec(v___x_2048_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2053_; 
if (v_isShared_2051_ == 0)
{
lean_ctor_set(v___x_2050_, 0, v_res_2039_);
v___x_2053_ = v___x_2050_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_res_2039_);
v___x_2053_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
return v___x_2053_;
}
}
}
else
{
lean_object* v_a_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2064_; 
lean_dec(v_res_2039_);
v_a_2057_ = lean_ctor_get(v___x_2048_, 0);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___x_2048_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2059_ = v___x_2048_;
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_a_2057_);
lean_dec(v___x_2048_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2062_; 
if (v_isShared_2060_ == 0)
{
v___x_2062_ = v___x_2059_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_a_2057_);
v___x_2062_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
return v___x_2062_;
}
}
}
}
else
{
lean_object* v___x_2065_; 
lean_dec(v___x_2045_);
v___x_2065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2065_, 0, v_res_2039_);
return v___x_2065_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29___boxed(lean_object* v_id_2066_, lean_object* v_enableLog_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
uint8_t v_enableLog_boxed_2073_; lean_object* v_res_2074_; 
v_enableLog_boxed_2073_ = lean_unbox(v_enableLog_2067_);
v_res_2074_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29(v_id_2066_, v_enableLog_boxed_2073_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
return v_res_2074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23(lean_object* v_view_2075_, lean_object* v_findLocalDecl_x3f_2076_, lean_object* v_n_2077_, lean_object* v_projs_2078_, lean_object* v_auxDecl_x3f_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v_auxDecl_x3f_2093_; lean_object* v_imported_2124_; lean_object* v_ctx_2125_; lean_object* v_scopes_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; 
v_imported_2124_ = lean_ctor_get(v_view_2075_, 1);
v_ctx_2125_ = lean_ctor_get(v_view_2075_, 2);
v_scopes_2126_ = lean_ctor_get(v_view_2075_, 3);
lean_inc(v_scopes_2126_);
lean_inc(v_ctx_2125_);
lean_inc(v_imported_2124_);
lean_inc(v_n_2077_);
v___x_2127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2127_, 0, v_n_2077_);
lean_ctor_set(v___x_2127_, 1, v_imported_2124_);
lean_ctor_set(v___x_2127_, 2, v_ctx_2125_);
lean_ctor_set(v___x_2127_, 3, v_scopes_2126_);
lean_inc_ref(v_findLocalDecl_x3f_2076_);
v___x_2128_ = lean_apply_1(v_findLocalDecl_x3f_2076_, v___x_2127_);
if (lean_obj_tag(v___x_2128_) == 1)
{
lean_object* v_val_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2144_; 
v_val_2129_ = lean_ctor_get(v___x_2128_, 0);
v_isSharedCheck_2144_ = !lean_is_exclusive(v___x_2128_);
if (v_isSharedCheck_2144_ == 0)
{
v___x_2131_ = v___x_2128_;
v_isShared_2132_ = v_isSharedCheck_2144_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_val_2129_);
lean_dec(v___x_2128_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2144_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
uint8_t v___x_2133_; 
v___x_2133_ = l_Lean_LocalDecl_isAuxDecl(v_val_2129_);
if (v___x_2133_ == 0)
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2137_; 
lean_dec(v_auxDecl_x3f_2079_);
lean_dec(v_n_2077_);
lean_dec_ref(v_findLocalDecl_x3f_2076_);
lean_dec_ref(v_view_2075_);
v___x_2134_ = l_Lean_LocalDecl_toExpr(v_val_2129_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2134_);
lean_ctor_set(v___x_2135_, 1, v_projs_2078_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v___x_2135_);
v___x_2137_ = v___x_2131_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v___x_2135_);
v___x_2137_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
lean_object* v___x_2138_; 
v___x_2138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2137_);
return v___x_2138_;
}
}
else
{
if (lean_obj_tag(v_auxDecl_x3f_2079_) == 0)
{
lean_object* v___x_2140_; lean_object* v___x_2142_; 
lean_inc(v_projs_2078_);
v___x_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2140_, 0, v_val_2129_);
lean_ctor_set(v___x_2140_, 1, v_projs_2078_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v___x_2140_);
v___x_2142_ = v___x_2131_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v___x_2140_);
v___x_2142_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
v_auxDecl_x3f_2093_ = v___x_2142_;
goto v___jp_2092_;
}
}
else
{
lean_del_object(v___x_2131_);
lean_dec(v_val_2129_);
v_auxDecl_x3f_2093_ = v_auxDecl_x3f_2079_;
goto v___jp_2092_;
}
}
}
}
else
{
lean_dec(v___x_2128_);
v_auxDecl_x3f_2093_ = v_auxDecl_x3f_2079_;
goto v___jp_2092_;
}
v___jp_2085_:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2088_ = l_Lean_LocalDecl_toExpr(v___y_2086_);
v___x_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2088_);
lean_ctor_set(v___x_2089_, 1, v___y_2087_);
v___x_2090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
v___x_2091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2090_);
return v___x_2091_;
}
v___jp_2092_:
{
if (lean_obj_tag(v_n_2077_) == 1)
{
lean_object* v_pre_2094_; lean_object* v_str_2095_; lean_object* v___x_2096_; 
v_pre_2094_ = lean_ctor_get(v_n_2077_, 0);
lean_inc(v_pre_2094_);
v_str_2095_ = lean_ctor_get(v_n_2077_, 1);
lean_inc_ref(v_str_2095_);
lean_dec_ref_known(v_n_2077_, 2);
v___x_2096_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2096_, 0, v_str_2095_);
lean_ctor_set(v___x_2096_, 1, v_projs_2078_);
v_n_2077_ = v_pre_2094_;
v_projs_2078_ = v___x_2096_;
v_auxDecl_x3f_2079_ = v_auxDecl_x3f_2093_;
goto _start;
}
else
{
lean_dec(v_projs_2078_);
lean_dec(v_n_2077_);
lean_dec_ref(v_findLocalDecl_x3f_2076_);
if (lean_obj_tag(v_auxDecl_x3f_2093_) == 1)
{
lean_object* v_val_2098_; lean_object* v_fst_2099_; lean_object* v_snd_2100_; uint8_t v___x_2101_; 
v_val_2098_ = lean_ctor_get(v_auxDecl_x3f_2093_, 0);
lean_inc(v_val_2098_);
lean_dec_ref_known(v_auxDecl_x3f_2093_, 1);
v_fst_2099_ = lean_ctor_get(v_val_2098_, 0);
lean_inc(v_fst_2099_);
v_snd_2100_ = lean_ctor_get(v_val_2098_, 1);
lean_inc(v_snd_2100_);
lean_dec(v_val_2098_);
v___x_2101_ = l_List_isEmpty___redArg(v_snd_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2102_ = l_Lean_MacroScopesView_review(v_view_2075_);
v___x_2103_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29(v___x_2102_, v___x_2101_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
if (lean_obj_tag(v___x_2103_) == 0)
{
lean_object* v_a_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2113_; 
v_a_2104_ = lean_ctor_get(v___x_2103_, 0);
v_isSharedCheck_2113_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2113_ == 0)
{
v___x_2106_ = v___x_2103_;
v_isShared_2107_ = v_isSharedCheck_2113_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_a_2104_);
lean_dec(v___x_2103_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2113_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
uint8_t v___x_2108_; 
v___x_2108_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__30(v_snd_2100_, v_a_2104_);
lean_dec(v_a_2104_);
if (v___x_2108_ == 0)
{
lean_del_object(v___x_2106_);
v___y_2086_ = v_fst_2099_;
v___y_2087_ = v_snd_2100_;
goto v___jp_2085_;
}
else
{
lean_object* v___x_2109_; lean_object* v___x_2111_; 
lean_dec(v_snd_2100_);
lean_dec(v_fst_2099_);
v___x_2109_ = lean_box(0);
if (v_isShared_2107_ == 0)
{
lean_ctor_set(v___x_2106_, 0, v___x_2109_);
v___x_2111_ = v___x_2106_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2109_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
else
{
lean_object* v_a_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2121_; 
lean_dec(v_snd_2100_);
lean_dec(v_fst_2099_);
v_a_2114_ = lean_ctor_get(v___x_2103_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2116_ = v___x_2103_;
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_a_2114_);
lean_dec(v___x_2103_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2119_; 
if (v_isShared_2117_ == 0)
{
v___x_2119_ = v___x_2116_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_a_2114_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
else
{
lean_dec_ref(v_view_2075_);
v___y_2086_ = v_fst_2099_;
v___y_2087_ = v_snd_2100_;
goto v___jp_2085_;
}
}
else
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_dec(v_auxDecl_x3f_2093_);
lean_dec_ref(v_view_2075_);
v___x_2122_ = lean_box(0);
v___x_2123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
return v___x_2123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23___boxed(lean_object* v_view_2145_, lean_object* v_findLocalDecl_x3f_2146_, lean_object* v_n_2147_, lean_object* v_projs_2148_, lean_object* v_auxDecl_x3f_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23(v_view_2145_, v_findLocalDecl_x3f_2146_, v_n_2147_, v_projs_2148_, v_auxDecl_x3f_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_);
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
return v_res_2155_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg(lean_object* v_localDecl_x3f_2156_, lean_object* v_givenName_2157_, lean_object* v_as_2158_, lean_object* v_i_2159_){
_start:
{
lean_object* v_zero_2160_; uint8_t v_isZero_2161_; 
v_zero_2160_ = lean_unsigned_to_nat(0u);
v_isZero_2161_ = lean_nat_dec_eq(v_i_2159_, v_zero_2160_);
if (v_isZero_2161_ == 1)
{
lean_object* v___x_2162_; 
lean_dec(v_i_2159_);
v___x_2162_ = lean_box(0);
return v___x_2162_;
}
else
{
lean_object* v_one_2163_; lean_object* v_n_2164_; lean_object* v___x_2165_; 
v_one_2163_ = lean_unsigned_to_nat(1u);
v_n_2164_ = lean_nat_sub(v_i_2159_, v_one_2163_);
lean_dec(v_i_2159_);
v___x_2165_ = lean_array_fget_borrowed(v_as_2158_, v_n_2164_);
if (lean_obj_tag(v___x_2165_) == 0)
{
v_i_2159_ = v_n_2164_;
goto _start;
}
else
{
lean_object* v_val_2167_; uint8_t v___x_2168_; 
v_val_2167_ = lean_ctor_get(v___x_2165_, 0);
v___x_2168_ = l_Lean_LocalDecl_isAuxDecl(v_val_2167_);
if (v___x_2168_ == 0)
{
if (lean_obj_tag(v_localDecl_x3f_2156_) == 0)
{
v_i_2159_ = v_n_2164_;
goto _start;
}
else
{
lean_dec(v_n_2164_);
lean_inc_ref(v_localDecl_x3f_2156_);
return v_localDecl_x3f_2156_;
}
}
else
{
lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = l_Lean_LocalDecl_userName(v_val_2167_);
v___x_2171_ = lean_name_eq(v___x_2170_, v_givenName_2157_);
lean_dec(v___x_2170_);
if (v___x_2171_ == 0)
{
v_i_2159_ = v_n_2164_;
goto _start;
}
else
{
lean_dec(v_n_2164_);
lean_inc_ref(v___x_2165_);
return v___x_2165_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg___boxed(lean_object* v_localDecl_x3f_2173_, lean_object* v_givenName_2174_, lean_object* v_as_2175_, lean_object* v_i_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg(v_localDecl_x3f_2173_, v_givenName_2174_, v_as_2175_, v_i_2176_);
lean_dec_ref(v_as_2175_);
lean_dec(v_givenName_2174_);
lean_dec(v_localDecl_x3f_2173_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg(lean_object* v_localDecl_x3f_2178_, lean_object* v_givenName_2179_, lean_object* v_as_2180_, lean_object* v_i_2181_){
_start:
{
lean_object* v_zero_2182_; uint8_t v_isZero_2183_; 
v_zero_2182_ = lean_unsigned_to_nat(0u);
v_isZero_2183_ = lean_nat_dec_eq(v_i_2181_, v_zero_2182_);
if (v_isZero_2183_ == 1)
{
lean_object* v___x_2184_; 
lean_dec(v_i_2181_);
v___x_2184_ = lean_box(0);
return v___x_2184_;
}
else
{
lean_object* v_one_2185_; lean_object* v_n_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; 
v_one_2185_ = lean_unsigned_to_nat(1u);
v_n_2186_ = lean_nat_sub(v_i_2181_, v_one_2185_);
lean_dec(v_i_2181_);
v___x_2187_ = lean_array_fget_borrowed(v_as_2180_, v_n_2186_);
v___x_2188_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27(v_localDecl_x3f_2178_, v_givenName_2179_, v___x_2187_);
if (lean_obj_tag(v___x_2188_) == 0)
{
v_i_2181_ = v_n_2186_;
goto _start;
}
else
{
lean_dec(v_n_2186_);
return v___x_2188_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27(lean_object* v_localDecl_x3f_2190_, lean_object* v_givenName_2191_, lean_object* v_x_2192_){
_start:
{
if (lean_obj_tag(v_x_2192_) == 0)
{
lean_object* v_cs_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v_cs_2193_ = lean_ctor_get(v_x_2192_, 0);
v___x_2194_ = lean_array_get_size(v_cs_2193_);
v___x_2195_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg(v_localDecl_x3f_2190_, v_givenName_2191_, v_cs_2193_, v___x_2194_);
return v___x_2195_;
}
else
{
lean_object* v_vs_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v_vs_2196_ = lean_ctor_get(v_x_2192_, 0);
v___x_2197_ = lean_array_get_size(v_vs_2196_);
v___x_2198_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg(v_localDecl_x3f_2190_, v_givenName_2191_, v_vs_2196_, v___x_2197_);
return v___x_2198_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27___boxed(lean_object* v_localDecl_x3f_2199_, lean_object* v_givenName_2200_, lean_object* v_x_2201_){
_start:
{
lean_object* v_res_2202_; 
v_res_2202_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27(v_localDecl_x3f_2199_, v_givenName_2200_, v_x_2201_);
lean_dec_ref(v_x_2201_);
lean_dec(v_givenName_2200_);
lean_dec(v_localDecl_x3f_2199_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg___boxed(lean_object* v_localDecl_x3f_2203_, lean_object* v_givenName_2204_, lean_object* v_as_2205_, lean_object* v_i_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg(v_localDecl_x3f_2203_, v_givenName_2204_, v_as_2205_, v_i_2206_);
lean_dec_ref(v_as_2205_);
lean_dec(v_givenName_2204_);
lean_dec(v_localDecl_x3f_2203_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22(lean_object* v_localDecl_x3f_2208_, lean_object* v_givenName_2209_, lean_object* v_t_2210_){
_start:
{
lean_object* v_root_2211_; lean_object* v_tail_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v_root_2211_ = lean_ctor_get(v_t_2210_, 0);
v_tail_2212_ = lean_ctor_get(v_t_2210_, 1);
v___x_2213_ = lean_array_get_size(v_tail_2212_);
v___x_2214_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg(v_localDecl_x3f_2208_, v_givenName_2209_, v_tail_2212_, v___x_2213_);
if (lean_obj_tag(v___x_2214_) == 0)
{
lean_object* v___x_2215_; 
v___x_2215_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27(v_localDecl_x3f_2208_, v_givenName_2209_, v_root_2211_);
return v___x_2215_;
}
else
{
return v___x_2214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22___boxed(lean_object* v_localDecl_x3f_2216_, lean_object* v_givenName_2217_, lean_object* v_t_2218_){
_start:
{
lean_object* v_res_2219_; 
v_res_2219_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22(v_localDecl_x3f_2216_, v_givenName_2217_, v_t_2218_);
lean_dec_ref(v_t_2218_);
lean_dec(v_givenName_2217_);
lean_dec(v_localDecl_x3f_2216_);
return v_res_2219_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg(lean_object* v_t_2220_, lean_object* v_k_2221_){
_start:
{
if (lean_obj_tag(v_t_2220_) == 0)
{
lean_object* v_k_2222_; lean_object* v_v_2223_; lean_object* v_l_2224_; lean_object* v_r_2225_; uint8_t v___x_2226_; 
v_k_2222_ = lean_ctor_get(v_t_2220_, 1);
v_v_2223_ = lean_ctor_get(v_t_2220_, 2);
v_l_2224_ = lean_ctor_get(v_t_2220_, 3);
v_r_2225_ = lean_ctor_get(v_t_2220_, 4);
v___x_2226_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2221_, v_k_2222_);
switch(v___x_2226_)
{
case 0:
{
v_t_2220_ = v_l_2224_;
goto _start;
}
case 1:
{
lean_object* v___x_2228_; 
lean_inc(v_v_2223_);
v___x_2228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2228_, 0, v_v_2223_);
return v___x_2228_;
}
default: 
{
v_t_2220_ = v_r_2225_;
goto _start;
}
}
}
else
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_box(0);
return v___x_2230_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg___boxed(lean_object* v_t_2231_, lean_object* v_k_2232_){
_start:
{
lean_object* v_res_2233_; 
v_res_2233_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg(v_t_2231_, v_k_2232_);
lean_dec(v_k_2232_);
lean_dec(v_t_2231_);
return v_res_2233_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0(lean_object* v_localDecl_2234_, lean_object* v_givenName_2235_){
_start:
{
lean_object* v___x_2236_; uint8_t v___x_2237_; 
v___x_2236_ = l_Lean_LocalDecl_userName(v_localDecl_2234_);
v___x_2237_ = lean_name_eq(v___x_2236_, v_givenName_2235_);
lean_dec(v___x_2236_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2238_; 
lean_dec_ref(v_localDecl_2234_);
v___x_2238_ = lean_box(0);
return v___x_2238_;
}
else
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2239_, 0, v_localDecl_2234_);
return v___x_2239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0___boxed(lean_object* v_localDecl_2240_, lean_object* v_givenName_2241_){
_start:
{
lean_object* v_res_2242_; 
v_res_2242_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0(v_localDecl_2240_, v_givenName_2241_);
lean_dec(v_givenName_2241_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg(lean_object* v_givenName_2243_, lean_object* v_auxDeclToFullName_2244_, lean_object* v___x_2245_, lean_object* v_givenNameView_2246_, lean_object* v_as_2247_, lean_object* v_i_2248_){
_start:
{
lean_object* v_zero_2249_; uint8_t v_isZero_2250_; 
v_zero_2249_ = lean_unsigned_to_nat(0u);
v_isZero_2250_ = lean_nat_dec_eq(v_i_2248_, v_zero_2249_);
if (v_isZero_2250_ == 1)
{
lean_object* v___x_2251_; 
lean_dec(v_i_2248_);
lean_dec_ref(v_givenNameView_2246_);
lean_dec(v___x_2245_);
v___x_2251_ = lean_box(0);
return v___x_2251_;
}
else
{
lean_object* v_one_2252_; lean_object* v_n_2253_; lean_object* v___y_2255_; lean_object* v___x_2257_; 
v_one_2252_ = lean_unsigned_to_nat(1u);
v_n_2253_ = lean_nat_sub(v_i_2248_, v_one_2252_);
lean_dec(v_i_2248_);
v___x_2257_ = lean_array_fget_borrowed(v_as_2247_, v_n_2253_);
if (lean_obj_tag(v___x_2257_) == 0)
{
v_i_2248_ = v_n_2253_;
goto _start;
}
else
{
lean_object* v_val_2259_; uint8_t v___x_2260_; 
v_val_2259_ = lean_ctor_get(v___x_2257_, 0);
v___x_2260_ = l_Lean_LocalDecl_isAuxDecl(v_val_2259_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; 
lean_inc(v_val_2259_);
v___x_2261_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0(v_val_2259_, v_givenName_2243_);
v___y_2255_ = v___x_2261_;
goto v___jp_2254_;
}
else
{
lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2262_ = l_Lean_LocalDecl_fvarId(v_val_2259_);
v___x_2263_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg(v_auxDeclToFullName_2244_, v___x_2262_);
lean_dec(v___x_2262_);
if (lean_obj_tag(v___x_2263_) == 1)
{
lean_object* v_val_2264_; lean_object* v_fullDeclView_2265_; lean_object* v_name_2266_; lean_object* v_imported_2267_; lean_object* v_ctx_2268_; lean_object* v_scopes_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2289_; 
v_val_2264_ = lean_ctor_get(v___x_2263_, 0);
lean_inc(v_val_2264_);
lean_dec_ref_known(v___x_2263_, 1);
v_fullDeclView_2265_ = l_Lean_extractMacroScopes(v_val_2264_);
v_name_2266_ = lean_ctor_get(v_fullDeclView_2265_, 0);
v_imported_2267_ = lean_ctor_get(v_fullDeclView_2265_, 1);
v_ctx_2268_ = lean_ctor_get(v_fullDeclView_2265_, 2);
v_scopes_2269_ = lean_ctor_get(v_fullDeclView_2265_, 3);
v_isSharedCheck_2289_ = !lean_is_exclusive(v_fullDeclView_2265_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2271_ = v_fullDeclView_2265_;
v_isShared_2272_ = v_isSharedCheck_2289_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_scopes_2269_);
lean_inc(v_ctx_2268_);
lean_inc(v_imported_2267_);
lean_inc(v_name_2266_);
lean_dec(v_fullDeclView_2265_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2289_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
lean_object* v___y_2274_; lean_object* v___x_2287_; 
lean_inc(v_name_2266_);
v___x_2287_ = l_Lean_privateToUserName_x3f(v_name_2266_);
if (lean_obj_tag(v___x_2287_) == 0)
{
v___y_2274_ = v_name_2266_;
goto v___jp_2273_;
}
else
{
lean_object* v_val_2288_; 
lean_dec(v_name_2266_);
v_val_2288_ = lean_ctor_get(v___x_2287_, 0);
lean_inc(v_val_2288_);
lean_dec_ref_known(v___x_2287_, 1);
v___y_2274_ = v_val_2288_;
goto v___jp_2273_;
}
v___jp_2273_:
{
lean_object* v_fullDeclView_2276_; 
if (v_isShared_2272_ == 0)
{
lean_ctor_set(v___x_2271_, 0, v___y_2274_);
v_fullDeclView_2276_ = v___x_2271_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v___y_2274_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v_imported_2267_);
lean_ctor_set(v_reuseFailAlloc_2286_, 2, v_ctx_2268_);
lean_ctor_set(v_reuseFailAlloc_2286_, 3, v_scopes_2269_);
v_fullDeclView_2276_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
lean_object* v_fullDeclName_2277_; uint8_t v___x_2278_; 
lean_inc_ref(v_fullDeclView_2276_);
v_fullDeclName_2277_ = l_Lean_MacroScopesView_review(v_fullDeclView_2276_);
v___x_2278_ = l_Lean_Name_isPrefixOf(v___x_2245_, v_fullDeclName_2277_);
if (v___x_2278_ == 0)
{
lean_object* v___x_2279_; 
lean_dec_ref(v_fullDeclView_2276_);
lean_inc(v___x_2245_);
lean_inc_ref(v_givenNameView_2246_);
lean_inc(v_val_2259_);
v___x_2279_ = l___private_Lean_ResolveName_0__Lean_resolveLocalName_go(v_val_2259_, v_givenNameView_2246_, v_fullDeclName_2277_, v___x_2245_);
lean_dec(v_fullDeclName_2277_);
v___y_2255_ = v___x_2279_;
goto v___jp_2254_;
}
else
{
lean_object* v___x_2280_; lean_object* v_localDeclNameView_2281_; uint8_t v___x_2282_; 
lean_dec(v_fullDeclName_2277_);
v___x_2280_ = l_Lean_LocalDecl_userName(v_val_2259_);
v_localDeclNameView_2281_ = l_Lean_extractMacroScopes(v___x_2280_);
v___x_2282_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_2281_, v_givenNameView_2246_);
lean_dec_ref(v_localDeclNameView_2281_);
if (v___x_2282_ == 0)
{
lean_dec_ref(v_fullDeclView_2276_);
v_i_2248_ = v_n_2253_;
goto _start;
}
else
{
uint8_t v___x_2284_; 
v___x_2284_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_2246_, v_fullDeclView_2276_);
lean_dec_ref(v_fullDeclView_2276_);
if (v___x_2284_ == 0)
{
v_i_2248_ = v_n_2253_;
goto _start;
}
else
{
lean_dec(v_n_2253_);
lean_dec_ref(v_givenNameView_2246_);
lean_dec(v___x_2245_);
lean_inc_ref(v___x_2257_);
return v___x_2257_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2290_; 
lean_dec(v___x_2263_);
lean_inc(v_val_2259_);
v___x_2290_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___lam__0(v_val_2259_, v_givenName_2243_);
v___y_2255_ = v___x_2290_;
goto v___jp_2254_;
}
}
}
v___jp_2254_:
{
if (lean_obj_tag(v___y_2255_) == 0)
{
v_i_2248_ = v_n_2253_;
goto _start;
}
else
{
lean_dec(v_n_2253_);
lean_dec_ref(v_givenNameView_2246_);
lean_dec(v___x_2245_);
return v___y_2255_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg___boxed(lean_object* v_givenName_2291_, lean_object* v_auxDeclToFullName_2292_, lean_object* v___x_2293_, lean_object* v_givenNameView_2294_, lean_object* v_as_2295_, lean_object* v_i_2296_){
_start:
{
lean_object* v_res_2297_; 
v_res_2297_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg(v_givenName_2291_, v_auxDeclToFullName_2292_, v___x_2293_, v_givenNameView_2294_, v_as_2295_, v_i_2296_);
lean_dec_ref(v_as_2295_);
lean_dec(v_auxDeclToFullName_2292_);
lean_dec(v_givenName_2291_);
return v_res_2297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg(lean_object* v_givenName_2298_, lean_object* v_auxDeclToFullName_2299_, lean_object* v___x_2300_, lean_object* v_givenNameView_2301_, lean_object* v_as_2302_, lean_object* v_i_2303_){
_start:
{
lean_object* v_zero_2304_; uint8_t v_isZero_2305_; 
v_zero_2304_ = lean_unsigned_to_nat(0u);
v_isZero_2305_ = lean_nat_dec_eq(v_i_2303_, v_zero_2304_);
if (v_isZero_2305_ == 1)
{
lean_object* v___x_2306_; 
lean_dec(v_i_2303_);
lean_dec_ref(v_givenNameView_2301_);
lean_dec(v___x_2300_);
v___x_2306_ = lean_box(0);
return v___x_2306_;
}
else
{
lean_object* v_one_2307_; lean_object* v_n_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v_one_2307_ = lean_unsigned_to_nat(1u);
v_n_2308_ = lean_nat_sub(v_i_2303_, v_one_2307_);
lean_dec(v_i_2303_);
v___x_2309_ = lean_array_fget_borrowed(v_as_2302_, v_n_2308_);
lean_inc_ref(v_givenNameView_2301_);
lean_inc(v___x_2300_);
v___x_2310_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24(v_givenName_2298_, v_auxDeclToFullName_2299_, v___x_2300_, v_givenNameView_2301_, v___x_2309_);
if (lean_obj_tag(v___x_2310_) == 0)
{
v_i_2303_ = v_n_2308_;
goto _start;
}
else
{
lean_dec(v_n_2308_);
lean_dec_ref(v_givenNameView_2301_);
lean_dec(v___x_2300_);
return v___x_2310_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24(lean_object* v_givenName_2312_, lean_object* v_auxDeclToFullName_2313_, lean_object* v___x_2314_, lean_object* v_givenNameView_2315_, lean_object* v_x_2316_){
_start:
{
if (lean_obj_tag(v_x_2316_) == 0)
{
lean_object* v_cs_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v_cs_2317_ = lean_ctor_get(v_x_2316_, 0);
v___x_2318_ = lean_array_get_size(v_cs_2317_);
v___x_2319_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg(v_givenName_2312_, v_auxDeclToFullName_2313_, v___x_2314_, v_givenNameView_2315_, v_cs_2317_, v___x_2318_);
return v___x_2319_;
}
else
{
lean_object* v_vs_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; 
v_vs_2320_ = lean_ctor_get(v_x_2316_, 0);
v___x_2321_ = lean_array_get_size(v_vs_2320_);
v___x_2322_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg(v_givenName_2312_, v_auxDeclToFullName_2313_, v___x_2314_, v_givenNameView_2315_, v_vs_2320_, v___x_2321_);
return v___x_2322_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24___boxed(lean_object* v_givenName_2323_, lean_object* v_auxDeclToFullName_2324_, lean_object* v___x_2325_, lean_object* v_givenNameView_2326_, lean_object* v_x_2327_){
_start:
{
lean_object* v_res_2328_; 
v_res_2328_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24(v_givenName_2323_, v_auxDeclToFullName_2324_, v___x_2325_, v_givenNameView_2326_, v_x_2327_);
lean_dec_ref(v_x_2327_);
lean_dec(v_auxDeclToFullName_2324_);
lean_dec(v_givenName_2323_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg___boxed(lean_object* v_givenName_2329_, lean_object* v_auxDeclToFullName_2330_, lean_object* v___x_2331_, lean_object* v_givenNameView_2332_, lean_object* v_as_2333_, lean_object* v_i_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg(v_givenName_2329_, v_auxDeclToFullName_2330_, v___x_2331_, v_givenNameView_2332_, v_as_2333_, v_i_2334_);
lean_dec_ref(v_as_2333_);
lean_dec(v_auxDeclToFullName_2330_);
lean_dec(v_givenName_2329_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21(lean_object* v_givenName_2336_, lean_object* v_auxDeclToFullName_2337_, lean_object* v___x_2338_, lean_object* v_givenNameView_2339_, lean_object* v_t_2340_){
_start:
{
lean_object* v_root_2341_; lean_object* v_tail_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; 
v_root_2341_ = lean_ctor_get(v_t_2340_, 0);
v_tail_2342_ = lean_ctor_get(v_t_2340_, 1);
v___x_2343_ = lean_array_get_size(v_tail_2342_);
lean_inc_ref(v_givenNameView_2339_);
lean_inc(v___x_2338_);
v___x_2344_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg(v_givenName_2336_, v_auxDeclToFullName_2337_, v___x_2338_, v_givenNameView_2339_, v_tail_2342_, v___x_2343_);
if (lean_obj_tag(v___x_2344_) == 0)
{
lean_object* v___x_2345_; 
v___x_2345_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24(v_givenName_2336_, v_auxDeclToFullName_2337_, v___x_2338_, v_givenNameView_2339_, v_root_2341_);
return v___x_2345_;
}
else
{
lean_dec_ref(v_givenNameView_2339_);
lean_dec(v___x_2338_);
return v___x_2344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21___boxed(lean_object* v_givenName_2346_, lean_object* v_auxDeclToFullName_2347_, lean_object* v___x_2348_, lean_object* v_givenNameView_2349_, lean_object* v_t_2350_){
_start:
{
lean_object* v_res_2351_; 
v_res_2351_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21(v_givenName_2346_, v_auxDeclToFullName_2347_, v___x_2348_, v_givenNameView_2349_, v_t_2350_);
lean_dec_ref(v_t_2350_);
lean_dec(v_auxDeclToFullName_2347_);
lean_dec(v_givenName_2346_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___lam__0(lean_object* v_auxDeclToFullName_2352_, lean_object* v_currNamespace_2353_, lean_object* v_decls_2354_, lean_object* v_givenNameView_2355_){
_start:
{
lean_object* v_givenName_2356_; lean_object* v_localDecl_x3f_2357_; 
lean_inc_ref(v_givenNameView_2355_);
v_givenName_2356_ = l_Lean_MacroScopesView_review(v_givenNameView_2355_);
v_localDecl_x3f_2357_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21(v_givenName_2356_, v_auxDeclToFullName_2352_, v_currNamespace_2353_, v_givenNameView_2355_, v_decls_2354_);
if (lean_obj_tag(v_localDecl_x3f_2357_) == 0)
{
lean_object* v___x_2358_; 
v___x_2358_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22(v_localDecl_x3f_2357_, v_givenName_2356_, v_decls_2354_);
lean_dec(v_givenName_2356_);
return v___x_2358_;
}
else
{
lean_dec(v_givenName_2356_);
return v_localDecl_x3f_2357_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___lam__0___boxed(lean_object* v_auxDeclToFullName_2359_, lean_object* v_currNamespace_2360_, lean_object* v_decls_2361_, lean_object* v_givenNameView_2362_){
_start:
{
lean_object* v_res_2363_; 
v_res_2363_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___lam__0(v_auxDeclToFullName_2359_, v_currNamespace_2360_, v_decls_2361_, v_givenNameView_2362_);
lean_dec_ref(v_decls_2361_);
lean_dec(v_auxDeclToFullName_2359_);
return v_res_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(lean_object* v_n_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_){
_start:
{
lean_object* v_lctx_2370_; lean_object* v_toCold_2371_; lean_object* v_decls_2372_; lean_object* v_auxDeclToFullName_2373_; lean_object* v_currNamespace_2374_; lean_object* v_view_2375_; lean_object* v_name_2376_; lean_object* v_findLocalDecl_x3f_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; 
v_lctx_2370_ = lean_ctor_get(v___y_2365_, 2);
v_toCold_2371_ = lean_ctor_get(v___y_2367_, 0);
v_decls_2372_ = lean_ctor_get(v_lctx_2370_, 1);
v_auxDeclToFullName_2373_ = lean_ctor_get(v_lctx_2370_, 2);
v_currNamespace_2374_ = lean_ctor_get(v_toCold_2371_, 4);
v_view_2375_ = l_Lean_extractMacroScopes(v_n_2364_);
v_name_2376_ = lean_ctor_get(v_view_2375_, 0);
lean_inc(v_name_2376_);
lean_inc_ref(v_decls_2372_);
lean_inc(v_currNamespace_2374_);
lean_inc(v_auxDeclToFullName_2373_);
v_findLocalDecl_x3f_2377_ = lean_alloc_closure((void*)(l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___lam__0___boxed), 4, 3);
lean_closure_set(v_findLocalDecl_x3f_2377_, 0, v_auxDeclToFullName_2373_);
lean_closure_set(v_findLocalDecl_x3f_2377_, 1, v_currNamespace_2374_);
lean_closure_set(v_findLocalDecl_x3f_2377_, 2, v_decls_2372_);
v___x_2378_ = lean_box(0);
v___x_2379_ = lean_box(0);
v___x_2380_ = l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23(v_view_2375_, v_findLocalDecl_x3f_2377_, v_name_2376_, v___x_2378_, v___x_2379_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_);
return v___x_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___boxed(lean_object* v_n_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_);
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(uint8_t v___x_2388_, lean_object* v_n_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v___x_2395_; 
v___x_2395_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
if (lean_obj_tag(v___x_2395_) == 0)
{
lean_object* v_a_2396_; lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2409_; 
v_a_2396_ = lean_ctor_get(v___x_2395_, 0);
v_isSharedCheck_2409_ = !lean_is_exclusive(v___x_2395_);
if (v_isSharedCheck_2409_ == 0)
{
v___x_2398_ = v___x_2395_;
v_isShared_2399_ = v_isSharedCheck_2409_;
goto v_resetjp_2397_;
}
else
{
lean_inc(v_a_2396_);
lean_dec(v___x_2395_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2409_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
if (lean_obj_tag(v_a_2396_) == 0)
{
uint8_t v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2403_; 
v___x_2400_ = 1;
v___x_2401_ = lean_box(v___x_2400_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 0, v___x_2401_);
v___x_2403_ = v___x_2398_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2404_; 
v_reuseFailAlloc_2404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2404_, 0, v___x_2401_);
v___x_2403_ = v_reuseFailAlloc_2404_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
return v___x_2403_;
}
}
else
{
lean_object* v___x_2405_; lean_object* v___x_2407_; 
lean_dec_ref_known(v_a_2396_, 1);
v___x_2405_ = lean_box(v___x_2388_);
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 0, v___x_2405_);
v___x_2407_ = v___x_2398_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v___x_2405_);
v___x_2407_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
return v___x_2407_;
}
}
}
}
else
{
lean_object* v_a_2410_; lean_object* v___x_2412_; uint8_t v_isShared_2413_; uint8_t v_isSharedCheck_2417_; 
v_a_2410_ = lean_ctor_get(v___x_2395_, 0);
v_isSharedCheck_2417_ = !lean_is_exclusive(v___x_2395_);
if (v_isSharedCheck_2417_ == 0)
{
v___x_2412_ = v___x_2395_;
v_isShared_2413_ = v_isSharedCheck_2417_;
goto v_resetjp_2411_;
}
else
{
lean_inc(v_a_2410_);
lean_dec(v___x_2395_);
v___x_2412_ = lean_box(0);
v_isShared_2413_ = v_isSharedCheck_2417_;
goto v_resetjp_2411_;
}
v_resetjp_2411_:
{
lean_object* v___x_2415_; 
if (v_isShared_2413_ == 0)
{
v___x_2415_ = v___x_2412_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_a_2410_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed(lean_object* v___x_2418_, lean_object* v_n_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
uint8_t v___x_48129__boxed_2425_; lean_object* v_res_2426_; 
v___x_48129__boxed_2425_ = lean_unbox(v___x_2418_);
v_res_2426_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(v___x_48129__boxed_2425_, v_n_2419_, v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_);
lean_dec(v___y_2423_);
lean_dec_ref(v___y_2422_);
lean_dec(v___y_2421_);
lean_dec_ref(v___y_2420_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object* v_n_u2080_2430_, uint8_t v_fullNames_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_){
_start:
{
uint8_t v___x_2437_; lean_object* v___f_2438_; lean_object* v___x_2439_; 
v___x_2437_ = 0;
v___f_2438_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0));
v___x_2439_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_2430_, v_fullNames_2431_, v___x_2437_, v___f_2438_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_);
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object* v_n_u2080_2440_, lean_object* v_fullNames_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_){
_start:
{
uint8_t v_fullNames_boxed_2447_; lean_object* v_res_2448_; 
v_fullNames_boxed_2447_ = lean_unbox(v_fullNames_2441_);
v_res_2448_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_n_u2080_2440_, v_fullNames_boxed_2447_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_);
lean_dec(v___y_2445_);
lean_dec_ref(v___y_2444_);
lean_dec(v___y_2443_);
lean_dec_ref(v___y_2442_);
return v_res_2448_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2450_; lean_object* v___x_2451_; 
v___x_2450_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2451_ = l_Lean_stringToMessageData(v___x_2450_);
return v___x_2451_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2455_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2456_ = l_Lean_MessageData_ofFormat(v___x_2455_);
return v___x_2456_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2458_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2459_ = l_Lean_stringToMessageData(v___x_2458_);
return v___x_2459_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; 
v___x_2461_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2462_ = l_Lean_stringToMessageData(v___x_2461_);
return v___x_2462_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2464_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2465_ = l_Lean_stringToMessageData(v___x_2464_);
return v___x_2465_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; 
v___x_2469_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2470_ = l_Lean_MessageData_ofFormat(v___x_2469_);
return v___x_2470_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2471_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2472_ = l_Lean_MessageData_hint_x27(v___x_2471_);
return v___x_2472_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2474_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2475_ = l_Lean_stringToMessageData(v___x_2474_);
return v___x_2475_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2479_; lean_object* v___x_2480_; 
v___x_2479_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2480_ = l_Lean_MessageData_ofFormat(v___x_2479_);
return v___x_2480_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; 
v___x_2487_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2488_ = l_Lean_MessageData_ofFormat(v___x_2487_);
return v___x_2488_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2489_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2489_);
return v___x_2490_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2491_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_2492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2492_, 0, v___x_2491_);
return v___x_2492_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2493_ = lean_box(1);
v___x_2494_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2495_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2496_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2495_);
lean_ctor_set(v___x_2496_, 1, v___x_2494_);
lean_ctor_set(v___x_2496_, 2, v___x_2493_);
return v___x_2496_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2499_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2500_ = lean_unsigned_to_nat(0u);
v___x_2501_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2500_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
lean_ctor_set(v___x_2501_, 2, v___x_2500_);
lean_ctor_set(v___x_2501_, 3, v___x_2500_);
lean_ctor_set(v___x_2501_, 4, v___x_2499_);
lean_ctor_set(v___x_2501_, 5, v___x_2499_);
lean_ctor_set(v___x_2501_, 6, v___x_2499_);
lean_ctor_set(v___x_2501_, 7, v___x_2499_);
lean_ctor_set(v___x_2501_, 8, v___x_2499_);
lean_ctor_set(v___x_2501_, 9, v___x_2499_);
lean_ctor_set(v___x_2501_, 10, v___x_2499_);
return v___x_2501_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2502_; 
v___x_2502_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v___x_2502_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
lean_ctor_set(v___x_2504_, 1, v___x_2503_);
return v___x_2504_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2505_ = lean_unsigned_to_nat(0u);
v___x_2506_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2507_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
lean_ctor_set(v___x_2507_, 1, v___x_2506_);
lean_ctor_set(v___x_2507_, 2, v___x_2505_);
return v___x_2507_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2508_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2508_);
lean_ctor_set(v___x_2509_, 1, v___x_2508_);
return v___x_2509_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2510_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2511_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2512_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2513_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2514_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2515_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2516_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2516_, 0, v___x_2515_);
lean_ctor_set(v___x_2516_, 1, v___x_2514_);
lean_ctor_set(v___x_2516_, 2, v___x_2513_);
lean_ctor_set(v___x_2516_, 3, v___x_2514_);
lean_ctor_set(v___x_2516_, 4, v___x_2514_);
lean_ctor_set(v___x_2516_, 5, v___x_2514_);
lean_ctor_set(v___x_2516_, 6, v___x_2512_);
lean_ctor_set(v___x_2516_, 7, v___x_2511_);
lean_ctor_set(v___x_2516_, 8, v___x_2510_);
return v___x_2516_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2517_; lean_object* v___x_2518_; 
v___x_2517_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2517_);
lean_ctor_set(v___x_2518_, 1, v___x_2517_);
lean_ctor_set(v___x_2518_, 2, v___x_2517_);
lean_ctor_set(v___x_2518_, 3, v___x_2517_);
lean_ctor_set(v___x_2518_, 4, v___x_2517_);
return v___x_2518_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2522_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2523_ = l_Lean_MessageData_ofFormat(v___x_2522_);
return v___x_2523_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2526_ = l_Lean_stringToMessageData(v___x_2525_);
return v___x_2526_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; 
v___x_2528_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2529_ = l_Lean_stringToMessageData(v___x_2528_);
return v___x_2529_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2531_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2532_ = l_Lean_stringToMessageData(v___x_2531_);
return v___x_2532_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
v___x_2534_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2535_ = l_Lean_stringToMessageData(v___x_2534_);
return v___x_2535_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; 
v___x_2537_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2538_ = l_Lean_stringToMessageData(v___x_2537_);
return v___x_2538_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2540_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2541_ = l_Lean_stringToMessageData(v___x_2540_);
return v___x_2541_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2543_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2544_ = l_Lean_stringToMessageData(v___x_2543_);
return v___x_2544_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2546_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2547_ = l_Lean_stringToMessageData(v___x_2546_);
return v___x_2547_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; 
v___x_2549_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2550_ = l_Lean_stringToMessageData(v___x_2549_);
return v___x_2550_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; 
v___x_2552_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2553_ = l_Lean_stringToMessageData(v___x_2552_);
return v___x_2553_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2555_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2556_ = l_Lean_stringToMessageData(v___x_2555_);
return v___x_2556_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2558_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2559_ = l_Lean_stringToMessageData(v___x_2558_);
return v___x_2559_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2562_ = l_Lean_stringToMessageData(v___x_2561_);
return v___x_2562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v___x_2563_, lean_object* v___x_2564_, lean_object* v___f_2565_, uint8_t v___x_2566_, lean_object* v___x_2567_, lean_object* v___x_2568_, lean_object* v_a_2569_, lean_object* v_declName_2570_, lean_object* v_stx_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2626_; lean_object* v___y_2627_; lean_object* v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2630_; lean_object* v___y_2631_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; lean_object* v_hint_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___y_2696_; lean_object* v___y_2697_; lean_object* v___y_2698_; lean_object* v___x_2700_; uint8_t v___x_2701_; 
v___x_2700_ = l_Lean_Name_mkStr2(v___x_2563_, v___x_2564_);
lean_inc(v_stx_2571_);
v___x_2701_ = l_Lean_Syntax_isOfKind(v_stx_2571_, v___x_2700_);
lean_dec(v___x_2700_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2702_; lean_object* v___x_2703_; 
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___x_2702_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2703_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2702_, v___y_2572_, v___y_2573_);
return v___x_2703_;
}
else
{
lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v_val_2715_; lean_object* v___y_2740_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v_msg_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v_a_2975_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v_since_x3f_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v_typeChanged_x3f_3017_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3031_; lean_object* v_text_x3f_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v_id_x3f_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___x_3057_; uint8_t v___x_3058_; 
v___x_2704_ = lean_unsigned_to_nat(0u);
v___x_2705_ = lean_unsigned_to_nat(1u);
v___x_3057_ = l_Lean_Syntax_getArg(v_stx_2571_, v___x_2705_);
v___x_3058_ = l_Lean_Syntax_isNone(v___x_3057_);
if (v___x_3058_ == 0)
{
uint8_t v___x_3059_; 
lean_inc(v___x_3057_);
v___x_3059_ = l_Lean_Syntax_matchesNull(v___x_3057_, v___x_2705_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
lean_dec(v___x_3057_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___x_3060_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3061_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3060_, v___y_2572_, v___y_2573_);
return v___x_3061_;
}
else
{
lean_object* v___x_3062_; lean_object* v___x_3063_; 
v___x_3062_ = l_Lean_Syntax_getArg(v___x_3057_, v___x_2704_);
lean_dec(v___x_3057_);
v___x_3063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
v_id_x3f_3045_ = v___x_3063_;
v___y_3046_ = v___y_2572_;
v___y_3047_ = v___y_2573_;
goto v___jp_3044_;
}
}
else
{
lean_object* v___x_3064_; 
lean_dec(v___x_3057_);
v___x_3064_ = lean_box(0);
v_id_x3f_3045_ = v___x_3064_;
v___y_3046_ = v___y_2572_;
v___y_3047_ = v___y_2573_;
goto v___jp_3044_;
}
v___jp_2706_:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; uint8_t v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2716_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2717_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2718_ = lean_box(0);
v___x_2719_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2720_, 0, v___f_2565_);
v___x_2721_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2717_);
lean_ctor_set(v___x_2721_, 1, v___x_2718_);
lean_ctor_set(v___x_2721_, 2, v___x_2718_);
lean_ctor_set(v___x_2721_, 3, v___x_2718_);
lean_ctor_set(v___x_2721_, 4, v___x_2719_);
lean_ctor_set(v___x_2721_, 5, v___x_2720_);
lean_inc(v_val_2715_);
v___x_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2722_, 0, v_val_2715_);
lean_ctor_set(v___x_2722_, 1, v_val_2715_);
v___x_2723_ = l_Lean_Syntax_ofRange(v___x_2722_, v___x_2701_);
v___x_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2724_, 0, v___x_2723_);
v___x_2725_ = 4;
v___x_2726_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2726_, 0, v___x_2721_);
lean_ctor_set(v___x_2726_, 1, v___x_2724_);
lean_ctor_set(v___x_2726_, 2, v___x_2718_);
lean_ctor_set_uint8(v___x_2726_, sizeof(void*)*3, v___x_2725_);
v___x_2727_ = lean_mk_empty_array_with_capacity(v___x_2705_);
v___x_2728_ = lean_array_push(v___x_2727_, v___x_2726_);
v___x_2729_ = l_Lean_MessageData_hint(v___x_2716_, v___x_2728_, v___x_2718_, v___x_2718_, v___x_2566_, v___y_2713_, v___y_2708_);
lean_dec_ref(v___x_2728_);
if (lean_obj_tag(v___x_2729_) == 0)
{
lean_object* v_a_2730_; 
v_a_2730_ = lean_ctor_get(v___x_2729_, 0);
lean_inc(v_a_2730_);
lean_dec_ref_known(v___x_2729_, 1);
v___y_2660_ = v___y_2707_;
v___y_2661_ = v___y_2709_;
v___y_2662_ = v___y_2710_;
v___y_2663_ = v___y_2711_;
v___y_2664_ = v___y_2712_;
v___y_2665_ = v___y_2714_;
v_hint_2666_ = v_a_2730_;
v___y_2667_ = v___y_2713_;
v___y_2668_ = v___y_2708_;
goto v___jp_2659_;
}
else
{
lean_object* v_a_2731_; lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2738_; 
lean_dec(v___y_2714_);
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
lean_dec(v___y_2710_);
lean_dec_ref(v___y_2709_);
lean_dec(v___y_2707_);
lean_dec(v_stx_2571_);
v_a_2731_ = lean_ctor_get(v___x_2729_, 0);
v_isSharedCheck_2738_ = !lean_is_exclusive(v___x_2729_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2733_ = v___x_2729_;
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
else
{
lean_inc(v_a_2731_);
lean_dec(v___x_2729_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___x_2736_; 
if (v_isShared_2734_ == 0)
{
v___x_2736_ = v___x_2733_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v_a_2731_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
return v___x_2736_;
}
}
}
}
v___jp_2739_:
{
if (lean_obj_tag(v___y_2747_) == 0)
{
lean_dec_ref(v___f_2565_);
v___y_2691_ = v___y_2741_;
v___y_2692_ = v___y_2740_;
v___y_2693_ = v___y_2742_;
v___y_2694_ = v___y_2743_;
v___y_2695_ = v___y_2744_;
v___y_2696_ = v___y_2746_;
v___y_2697_ = v___y_2745_;
v___y_2698_ = v___y_2747_;
goto v___jp_2690_;
}
else
{
lean_object* v_val_2748_; lean_object* v___x_2749_; 
v_val_2748_ = lean_ctor_get(v___y_2747_, 0);
v___x_2749_ = l_Lean_Syntax_getTailPos_x3f(v_val_2748_, v___x_2701_);
if (lean_obj_tag(v___x_2749_) == 1)
{
lean_object* v_val_2750_; 
v_val_2750_ = lean_ctor_get(v___x_2749_, 0);
lean_inc(v_val_2750_);
lean_dec_ref_known(v___x_2749_, 1);
v___y_2707_ = v___y_2741_;
v___y_2708_ = v___y_2740_;
v___y_2709_ = v___y_2742_;
v___y_2710_ = v___y_2743_;
v___y_2711_ = v___y_2744_;
v___y_2712_ = v___y_2746_;
v___y_2713_ = v___y_2745_;
v___y_2714_ = v___y_2747_;
v_val_2715_ = v_val_2750_;
goto v___jp_2706_;
}
else
{
lean_dec(v___x_2749_);
lean_dec_ref(v___f_2565_);
v___y_2691_ = v___y_2741_;
v___y_2692_ = v___y_2740_;
v___y_2693_ = v___y_2742_;
v___y_2694_ = v___y_2743_;
v___y_2695_ = v___y_2744_;
v___y_2696_ = v___y_2746_;
v___y_2697_ = v___y_2745_;
v___y_2698_ = v___y_2747_;
goto v___jp_2690_;
}
}
}
v___jp_2751_:
{
lean_object* v___x_2761_; 
lean_inc_ref(v___y_2752_);
v___x_2761_ = l_Lean_Environment_findConstVal_x3f(v___y_2752_, v_declName_2570_, v___x_2566_);
if (lean_obj_tag(v___x_2761_) == 1)
{
lean_object* v_val_2762_; lean_object* v___x_2763_; 
v_val_2762_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_val_2762_);
lean_dec_ref_known(v___x_2761_, 1);
v___x_2763_ = l_Lean_Environment_findConstVal_x3f(v___y_2752_, v___y_2753_, v___x_2566_);
if (lean_obj_tag(v___x_2763_) == 1)
{
lean_object* v_val_2764_; uint8_t v___x_2765_; uint8_t v___x_2766_; uint8_t v___x_2767_; lean_object* v___x_2768_; uint64_t v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
v_val_2764_ = lean_ctor_get(v___x_2763_, 0);
lean_inc(v_val_2764_);
lean_dec_ref_known(v___x_2763_, 1);
v___x_2765_ = 1;
v___x_2766_ = 0;
v___x_2767_ = 2;
v___x_2768_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2768_, 0, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 1, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 2, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 3, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 4, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 5, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 6, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 7, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 8, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 9, v___x_2765_);
lean_ctor_set_uint8(v___x_2768_, 10, v___x_2766_);
lean_ctor_set_uint8(v___x_2768_, 11, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 12, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 13, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 14, v___x_2767_);
lean_ctor_set_uint8(v___x_2768_, 15, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 16, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 17, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 18, v___x_2701_);
lean_ctor_set_uint8(v___x_2768_, 19, v___x_2566_);
lean_ctor_set_uint8(v___x_2768_, 20, v___x_2701_);
v___x_2769_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2768_);
v___x_2770_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2770_, 0, v___x_2768_);
lean_ctor_set_uint64(v___x_2770_, sizeof(void*)*1, v___x_2769_);
v___x_2771_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2772_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2773_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2774_ = lean_box(0);
lean_inc(v___x_2567_);
v___x_2775_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2775_, 0, v___x_2770_);
lean_ctor_set(v___x_2775_, 1, v___x_2567_);
lean_ctor_set(v___x_2775_, 2, v___x_2772_);
lean_ctor_set(v___x_2775_, 3, v___x_2773_);
lean_ctor_set(v___x_2775_, 4, v___x_2774_);
lean_ctor_set(v___x_2775_, 5, v___x_2704_);
lean_ctor_set(v___x_2775_, 6, v___x_2774_);
lean_ctor_set_uint8(v___x_2775_, sizeof(void*)*7, v___x_2566_);
lean_ctor_set_uint8(v___x_2775_, sizeof(void*)*7 + 1, v___x_2566_);
lean_ctor_set_uint8(v___x_2775_, sizeof(void*)*7 + 2, v___x_2566_);
lean_ctor_set_uint8(v___x_2775_, sizeof(void*)*7 + 3, v___x_2701_);
v___x_2776_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2777_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2778_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2779_, 0, v___x_2776_);
lean_ctor_set(v___x_2779_, 1, v___x_2777_);
lean_ctor_set(v___x_2779_, 2, v___x_2567_);
lean_ctor_set(v___x_2779_, 3, v___x_2771_);
lean_ctor_set(v___x_2779_, 4, v___x_2778_);
v___x_2780_ = lean_st_mk_ref(v___x_2779_);
v___x_2781_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_2762_, v_val_2764_, v___x_2775_, v___x_2780_, v___y_2759_, v___y_2760_);
lean_dec_ref_known(v___x_2775_, 7);
if (lean_obj_tag(v___x_2781_) == 0)
{
lean_object* v_a_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v_a_2782_ = lean_ctor_get(v___x_2781_, 0);
lean_inc(v_a_2782_);
lean_dec_ref_known(v___x_2781_, 1);
v___x_2783_ = lean_st_ref_get(v___x_2780_);
lean_dec(v___x_2780_);
lean_dec(v___x_2783_);
v___x_2784_ = lean_unbox(v_a_2782_);
lean_dec(v_a_2782_);
if (v___x_2784_ == 0)
{
if (lean_obj_tag(v___y_2758_) == 0)
{
if (lean_obj_tag(v___y_2756_) == 0)
{
v___y_2740_ = v___y_2760_;
v___y_2741_ = v___y_2754_;
v___y_2742_ = v_val_2764_;
v___y_2743_ = v___y_2755_;
v___y_2744_ = v_val_2762_;
v___y_2745_ = v___y_2759_;
v___y_2746_ = v___y_2756_;
v___y_2747_ = v___y_2757_;
goto v___jp_2739_;
}
else
{
lean_object* v_val_2785_; lean_object* v___x_2786_; 
v_val_2785_ = lean_ctor_get(v___y_2756_, 0);
v___x_2786_ = l_Lean_Syntax_getTailPos_x3f(v_val_2785_, v___x_2701_);
if (lean_obj_tag(v___x_2786_) == 0)
{
v___y_2740_ = v___y_2760_;
v___y_2741_ = v___y_2754_;
v___y_2742_ = v_val_2764_;
v___y_2743_ = v___y_2755_;
v___y_2744_ = v_val_2762_;
v___y_2745_ = v___y_2759_;
v___y_2746_ = v___y_2756_;
v___y_2747_ = v___y_2757_;
goto v___jp_2739_;
}
else
{
lean_object* v_val_2787_; 
v_val_2787_ = lean_ctor_get(v___x_2786_, 0);
lean_inc(v_val_2787_);
lean_dec_ref_known(v___x_2786_, 1);
v___y_2707_ = v___y_2754_;
v___y_2708_ = v___y_2760_;
v___y_2709_ = v_val_2764_;
v___y_2710_ = v___y_2755_;
v___y_2711_ = v_val_2762_;
v___y_2712_ = v___y_2756_;
v___y_2713_ = v___y_2759_;
v___y_2714_ = v___y_2757_;
v_val_2715_ = v_val_2787_;
goto v___jp_2706_;
}
}
}
else
{
lean_dec_ref_known(v___y_2758_, 1);
lean_dec(v_val_2764_);
lean_dec(v_val_2762_);
lean_dec_ref(v___f_2565_);
v___y_2643_ = v___y_2754_;
v___y_2644_ = v___y_2755_;
v___y_2645_ = v___y_2756_;
v___y_2646_ = v___y_2757_;
v___y_2647_ = v___y_2759_;
v___y_2648_ = v___y_2760_;
goto v___jp_2642_;
}
}
else
{
lean_dec(v_val_2764_);
lean_dec(v_val_2762_);
lean_dec_ref(v___f_2565_);
if (lean_obj_tag(v___y_2758_) == 0)
{
v___y_2643_ = v___y_2754_;
v___y_2644_ = v___y_2755_;
v___y_2645_ = v___y_2756_;
v___y_2646_ = v___y_2757_;
v___y_2647_ = v___y_2759_;
v___y_2648_ = v___y_2760_;
goto v___jp_2642_;
}
else
{
lean_object* v___x_2788_; lean_object* v___x_2789_; 
lean_dec_ref_known(v___y_2758_, 1);
v___x_2788_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2789_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2788_, v___y_2759_, v___y_2760_);
if (lean_obj_tag(v___x_2789_) == 0)
{
lean_dec_ref_known(v___x_2789_, 1);
v___y_2643_ = v___y_2754_;
v___y_2644_ = v___y_2755_;
v___y_2645_ = v___y_2756_;
v___y_2646_ = v___y_2757_;
v___y_2647_ = v___y_2759_;
v___y_2648_ = v___y_2760_;
goto v___jp_2642_;
}
else
{
lean_object* v_a_2790_; lean_object* v___x_2792_; uint8_t v_isShared_2793_; uint8_t v_isSharedCheck_2797_; 
lean_dec(v___y_2757_);
lean_dec(v___y_2756_);
lean_dec(v___y_2755_);
lean_dec(v___y_2754_);
lean_dec(v_stx_2571_);
v_a_2790_ = lean_ctor_get(v___x_2789_, 0);
v_isSharedCheck_2797_ = !lean_is_exclusive(v___x_2789_);
if (v_isSharedCheck_2797_ == 0)
{
v___x_2792_ = v___x_2789_;
v_isShared_2793_ = v_isSharedCheck_2797_;
goto v_resetjp_2791_;
}
else
{
lean_inc(v_a_2790_);
lean_dec(v___x_2789_);
v___x_2792_ = lean_box(0);
v_isShared_2793_ = v_isSharedCheck_2797_;
goto v_resetjp_2791_;
}
v_resetjp_2791_:
{
lean_object* v___x_2795_; 
if (v_isShared_2793_ == 0)
{
v___x_2795_ = v___x_2792_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v_a_2790_);
v___x_2795_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
return v___x_2795_;
}
}
}
}
}
}
else
{
lean_object* v_a_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2805_; 
lean_dec(v___x_2780_);
lean_dec(v_val_2764_);
lean_dec(v_val_2762_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2756_);
lean_dec(v___y_2755_);
lean_dec(v___y_2754_);
lean_dec(v_stx_2571_);
lean_dec_ref(v___f_2565_);
v_a_2798_ = lean_ctor_get(v___x_2781_, 0);
v_isSharedCheck_2805_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2805_ == 0)
{
v___x_2800_ = v___x_2781_;
v_isShared_2801_ = v_isSharedCheck_2805_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_a_2798_);
lean_dec(v___x_2781_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2805_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2803_; 
if (v_isShared_2801_ == 0)
{
v___x_2803_ = v___x_2800_;
goto v_reusejp_2802_;
}
else
{
lean_object* v_reuseFailAlloc_2804_; 
v_reuseFailAlloc_2804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2804_, 0, v_a_2798_);
v___x_2803_ = v_reuseFailAlloc_2804_;
goto v_reusejp_2802_;
}
v_reusejp_2802_:
{
return v___x_2803_;
}
}
}
}
else
{
lean_dec(v___x_2763_);
lean_dec(v_val_2762_);
lean_dec(v___y_2758_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___y_2643_ = v___y_2754_;
v___y_2644_ = v___y_2755_;
v___y_2645_ = v___y_2756_;
v___y_2646_ = v___y_2757_;
v___y_2647_ = v___y_2759_;
v___y_2648_ = v___y_2760_;
goto v___jp_2642_;
}
}
else
{
lean_dec(v___x_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2753_);
lean_dec_ref(v___y_2752_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___y_2643_ = v___y_2754_;
v___y_2644_ = v___y_2755_;
v___y_2645_ = v___y_2756_;
v___y_2646_ = v___y_2757_;
v___y_2647_ = v___y_2759_;
v___y_2648_ = v___y_2760_;
goto v___jp_2642_;
}
}
v___jp_2806_:
{
lean_object* v___x_2817_; 
v___x_2817_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msg_2814_, v___y_2815_, v___y_2816_);
if (lean_obj_tag(v___x_2817_) == 0)
{
lean_dec_ref_known(v___x_2817_, 1);
v___y_2752_ = v___y_2807_;
v___y_2753_ = v___y_2808_;
v___y_2754_ = v___y_2809_;
v___y_2755_ = v___y_2810_;
v___y_2756_ = v___y_2811_;
v___y_2757_ = v___y_2812_;
v___y_2758_ = v___y_2813_;
v___y_2759_ = v___y_2815_;
v___y_2760_ = v___y_2816_;
goto v___jp_2751_;
}
else
{
lean_object* v_a_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2825_; 
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec(v___y_2808_);
lean_dec_ref(v___y_2807_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v_a_2818_ = lean_ctor_get(v___x_2817_, 0);
v_isSharedCheck_2825_ = !lean_is_exclusive(v___x_2817_);
if (v_isSharedCheck_2825_ == 0)
{
v___x_2820_ = v___x_2817_;
v_isShared_2821_ = v_isSharedCheck_2825_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_a_2818_);
lean_dec(v___x_2817_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2825_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v___x_2823_; 
if (v_isShared_2821_ == 0)
{
v___x_2823_ = v___x_2820_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v_a_2818_);
v___x_2823_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
return v___x_2823_;
}
}
}
}
v___jp_2826_:
{
if (lean_obj_tag(v___y_2828_) == 1)
{
lean_object* v_val_2834_; lean_object* v___x_2835_; 
v_val_2834_ = lean_ctor_get(v___y_2828_, 0);
lean_inc_n(v_val_2834_, 2);
v___x_2835_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_val_2834_, v___x_2566_, v___y_2832_, v___y_2833_);
if (lean_obj_tag(v___x_2835_) == 0)
{
lean_object* v___x_2836_; lean_object* v_env_2837_; lean_object* v___x_2838_; lean_object* v_a_2839_; lean_object* v___x_2840_; uint8_t v___x_2841_; 
lean_dec_ref_known(v___x_2835_, 1);
v___x_2836_ = lean_st_ref_get(v___y_2833_);
v_env_2837_ = lean_ctor_get(v___x_2836_, 0);
lean_inc_ref(v_env_2837_);
lean_dec(v___x_2836_);
v___x_2838_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_2832_, v___y_2833_);
v_a_2839_ = lean_ctor_get(v___x_2838_, 0);
lean_inc(v_a_2839_);
lean_dec_ref(v___x_2838_);
v___x_2840_ = l_Lean_Linter_linter_deprecated;
v___x_2841_ = l_Lean_Linter_getLinterValue(v___x_2840_, v_a_2839_);
lean_dec(v_a_2839_);
if (v___x_2841_ == 0)
{
lean_dec_ref(v___x_2568_);
v___y_2752_ = v_env_2837_;
v___y_2753_ = v_val_2834_;
v___y_2754_ = v___y_2827_;
v___y_2755_ = v___y_2828_;
v___y_2756_ = v___y_2829_;
v___y_2757_ = v___y_2830_;
v___y_2758_ = v___y_2831_;
v___y_2759_ = v___y_2832_;
v___y_2760_ = v___y_2833_;
goto v___jp_2751_;
}
else
{
lean_object* v___x_2842_; lean_object* v___x_2843_; uint8_t v___x_2844_; 
v___x_2842_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2832_);
v___x_2843_ = l_Lean_Linter_linter_deprecated_deprecatedTarget;
v___x_2844_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2842_, v___x_2843_);
lean_dec_ref(v___x_2842_);
if (v___x_2844_ == 0)
{
lean_dec_ref(v___x_2568_);
v___y_2752_ = v_env_2837_;
v___y_2753_ = v_val_2834_;
v___y_2754_ = v___y_2827_;
v___y_2755_ = v___y_2828_;
v___y_2756_ = v___y_2829_;
v___y_2757_ = v___y_2830_;
v___y_2758_ = v___y_2831_;
v___y_2759_ = v___y_2832_;
v___y_2760_ = v___y_2833_;
goto v___jp_2751_;
}
else
{
lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2845_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2837_, v_val_2834_);
lean_inc(v_val_2834_);
lean_inc_ref(v_env_2837_);
v___x_2846_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v___x_2568_, v_a_2569_, v___x_2566_, v_env_2837_, v_val_2834_, v___x_2845_);
lean_dec(v___x_2845_);
if (lean_obj_tag(v___x_2846_) == 1)
{
lean_object* v_val_2847_; lean_object* v_name_2848_; lean_object* v_newName_x3f_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; 
v_val_2847_ = lean_ctor_get(v___x_2846_, 0);
lean_inc(v_val_2847_);
lean_dec_ref_known(v___x_2846_, 1);
v_name_2848_ = lean_ctor_get(v___x_2843_, 0);
v_newName_x3f_2849_ = lean_ctor_get(v_val_2847_, 0);
lean_inc(v_newName_x3f_2849_);
lean_dec(v_val_2847_);
v___x_2850_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_name_2848_);
v___x_2851_ = l_Lean_MessageData_ofName(v_name_2848_);
v___x_2852_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2850_);
lean_ctor_set(v___x_2852_, 1, v___x_2851_);
v___x_2853_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2854_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2854_, 0, v___x_2852_);
lean_ctor_set(v___x_2854_, 1, v___x_2853_);
v___x_2855_ = l_Lean_MessageData_note(v___x_2854_);
if (lean_obj_tag(v_newName_x3f_2849_) == 0)
{
lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2856_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2834_);
v___x_2857_ = l_Lean_MessageData_ofConstName(v_val_2834_, v___x_2701_);
v___x_2858_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2858_, 0, v___x_2856_);
lean_ctor_set(v___x_2858_, 1, v___x_2857_);
v___x_2859_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2860_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2858_);
lean_ctor_set(v___x_2860_, 1, v___x_2859_);
lean_inc(v_declName_2570_);
v___x_2861_ = l_Lean_MessageData_ofConstName(v_declName_2570_, v___x_2701_);
v___x_2862_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2862_, 0, v___x_2860_);
lean_ctor_set(v___x_2862_, 1, v___x_2861_);
v___x_2863_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2864_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2864_, 0, v___x_2862_);
lean_ctor_set(v___x_2864_, 1, v___x_2863_);
v___x_2865_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2864_);
lean_ctor_set(v___x_2865_, 1, v___x_2855_);
v___x_2866_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2865_, v___y_2832_, v___y_2833_);
if (lean_obj_tag(v___x_2866_) == 0)
{
lean_dec_ref_known(v___x_2866_, 1);
v___y_2752_ = v_env_2837_;
v___y_2753_ = v_val_2834_;
v___y_2754_ = v___y_2827_;
v___y_2755_ = v___y_2828_;
v___y_2756_ = v___y_2829_;
v___y_2757_ = v___y_2830_;
v___y_2758_ = v___y_2831_;
v___y_2759_ = v___y_2832_;
v___y_2760_ = v___y_2833_;
goto v___jp_2751_;
}
else
{
lean_object* v_a_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2874_; 
lean_dec_ref(v_env_2837_);
lean_dec_ref_known(v___y_2828_, 1);
lean_dec(v_val_2834_);
lean_dec(v___y_2831_);
lean_dec(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v_a_2867_ = lean_ctor_get(v___x_2866_, 0);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2866_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2869_ = v___x_2866_;
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_a_2867_);
lean_dec(v___x_2866_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v___x_2872_; 
if (v_isShared_2870_ == 0)
{
v___x_2872_ = v___x_2869_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_a_2867_);
v___x_2872_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
return v___x_2872_;
}
}
}
}
else
{
lean_object* v_val_2875_; uint8_t v___x_2876_; 
v_val_2875_ = lean_ctor_get(v_newName_x3f_2849_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v_newName_x3f_2849_, 1);
v___x_2876_ = lean_name_eq(v_val_2875_, v_val_2834_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2877_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2834_);
v___x_2878_ = l_Lean_MessageData_ofConstName(v_val_2834_, v___x_2701_);
v___x_2879_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2877_);
lean_ctor_set(v___x_2879_, 1, v___x_2878_);
v___x_2880_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2881_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2881_, 0, v___x_2879_);
lean_ctor_set(v___x_2881_, 1, v___x_2880_);
lean_inc(v_val_2875_);
v___x_2882_ = l_Lean_MessageData_ofConstName(v_val_2875_, v___x_2701_);
lean_inc_ref_n(v___x_2882_, 2);
v___x_2883_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2883_, 0, v___x_2881_);
lean_ctor_set(v___x_2883_, 1, v___x_2882_);
v___x_2884_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2885_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2883_);
lean_ctor_set(v___x_2885_, 1, v___x_2884_);
lean_inc(v_declName_2570_);
v___x_2886_ = l_Lean_MessageData_ofConstName(v_declName_2570_, v___x_2701_);
v___x_2887_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2887_, 0, v___x_2885_);
lean_ctor_set(v___x_2887_, 1, v___x_2886_);
v___x_2888_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2889_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2889_, 0, v___x_2887_);
lean_ctor_set(v___x_2889_, 1, v___x_2888_);
v___x_2890_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2889_);
lean_ctor_set(v___x_2890_, 1, v___x_2882_);
v___x_2891_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2892_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2890_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
v___x_2893_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2893_, 0, v___x_2892_);
lean_ctor_set(v___x_2893_, 1, v___x_2855_);
if (lean_obj_tag(v___y_2830_) == 1)
{
lean_object* v_val_2894_; lean_object* v___x_2895_; 
v_val_2894_ = lean_ctor_get(v___y_2830_, 0);
v___x_2895_ = l_Lean_Syntax_getRange_x3f(v_val_2894_, v___x_2701_);
if (lean_obj_tag(v___x_2895_) == 0)
{
lean_dec_ref(v___x_2882_);
lean_dec(v_val_2875_);
v___y_2807_ = v_env_2837_;
v___y_2808_ = v_val_2834_;
v___y_2809_ = v___y_2827_;
v___y_2810_ = v___y_2828_;
v___y_2811_ = v___y_2829_;
v___y_2812_ = v___y_2830_;
v___y_2813_ = v___y_2831_;
v_msg_2814_ = v___x_2893_;
v___y_2815_ = v___y_2832_;
v___y_2816_ = v___y_2833_;
goto v___jp_2806_;
}
else
{
lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2958_; 
v_isSharedCheck_2958_ = !lean_is_exclusive(v___x_2895_);
if (v_isSharedCheck_2958_ == 0)
{
lean_object* v_unused_2959_; 
v_unused_2959_ = lean_ctor_get(v___x_2895_, 0);
lean_dec(v_unused_2959_);
v___x_2897_ = v___x_2895_;
v_isShared_2898_ = v_isSharedCheck_2958_;
goto v_resetjp_2896_;
}
else
{
lean_dec(v___x_2895_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2958_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
uint8_t v___x_2899_; uint8_t v___x_2900_; uint8_t v___x_2901_; lean_object* v___x_2902_; uint64_t v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
v___x_2899_ = 1;
v___x_2900_ = 0;
v___x_2901_ = 2;
v___x_2902_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2902_, 0, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 1, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 2, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 3, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 4, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 5, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 6, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 7, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 8, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 9, v___x_2899_);
lean_ctor_set_uint8(v___x_2902_, 10, v___x_2900_);
lean_ctor_set_uint8(v___x_2902_, 11, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 12, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 13, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 14, v___x_2901_);
lean_ctor_set_uint8(v___x_2902_, 15, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 16, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 17, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 18, v___x_2844_);
lean_ctor_set_uint8(v___x_2902_, 19, v___x_2876_);
lean_ctor_set_uint8(v___x_2902_, 20, v___x_2844_);
v___x_2903_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2902_);
v___x_2904_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2904_, 0, v___x_2902_);
lean_ctor_set_uint64(v___x_2904_, sizeof(void*)*1, v___x_2903_);
v___x_2905_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2906_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2907_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2908_ = lean_box(0);
lean_inc_n(v___x_2567_, 2);
v___x_2909_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2909_, 0, v___x_2904_);
lean_ctor_set(v___x_2909_, 1, v___x_2567_);
lean_ctor_set(v___x_2909_, 2, v___x_2906_);
lean_ctor_set(v___x_2909_, 3, v___x_2907_);
lean_ctor_set(v___x_2909_, 4, v___x_2908_);
lean_ctor_set(v___x_2909_, 5, v___x_2704_);
lean_ctor_set(v___x_2909_, 6, v___x_2908_);
lean_ctor_set_uint8(v___x_2909_, sizeof(void*)*7, v___x_2566_);
lean_ctor_set_uint8(v___x_2909_, sizeof(void*)*7 + 1, v___x_2566_);
lean_ctor_set_uint8(v___x_2909_, sizeof(void*)*7 + 2, v___x_2566_);
lean_ctor_set_uint8(v___x_2909_, sizeof(void*)*7 + 3, v___x_2701_);
v___x_2910_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2911_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2912_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2910_);
lean_ctor_set(v___x_2913_, 1, v___x_2911_);
lean_ctor_set(v___x_2913_, 2, v___x_2567_);
lean_ctor_set(v___x_2913_, 3, v___x_2905_);
lean_ctor_set(v___x_2913_, 4, v___x_2912_);
v___x_2914_ = lean_st_mk_ref(v___x_2913_);
v___x_2915_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_val_2875_, v___x_2566_, v___x_2909_, v___x_2914_, v___y_2832_, v___y_2833_);
lean_dec_ref_known(v___x_2909_, 7);
if (lean_obj_tag(v___x_2915_) == 0)
{
lean_object* v_a_2916_; lean_object* v___x_2917_; 
v_a_2916_ = lean_ctor_get(v___x_2915_, 0);
lean_inc(v_a_2916_);
lean_dec_ref_known(v___x_2915_, 1);
v___x_2917_ = lean_st_ref_get(v___x_2914_);
lean_dec(v___x_2914_);
lean_dec(v___x_2917_);
if (lean_obj_tag(v_a_2916_) == 1)
{
lean_object* v_val_2918_; lean_object* v___x_2920_; uint8_t v_isShared_2921_; uint8_t v_isSharedCheck_2949_; 
v_val_2918_ = lean_ctor_get(v_a_2916_, 0);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_a_2916_);
if (v_isSharedCheck_2949_ == 0)
{
v___x_2920_ = v_a_2916_;
v_isShared_2921_ = v_isSharedCheck_2949_;
goto v_resetjp_2919_;
}
else
{
lean_inc(v_val_2918_);
lean_dec(v_a_2916_);
v___x_2920_ = lean_box(0);
v_isShared_2921_ = v_isSharedCheck_2949_;
goto v_resetjp_2919_;
}
v_resetjp_2919_:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2928_; 
v___x_2922_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2923_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2922_);
lean_ctor_set(v___x_2923_, 1, v___x_2882_);
v___x_2924_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2925_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2923_);
lean_ctor_set(v___x_2925_, 1, v___x_2924_);
v___x_2926_ = l_Lean_Name_toString(v_val_2918_, v___x_2701_);
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 0, v___x_2926_);
v___x_2928_ = v___x_2897_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___x_2926_);
v___x_2928_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2929_; uint8_t v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2935_; 
v___x_2929_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2928_);
lean_ctor_set(v___x_2929_, 1, v___x_2908_);
lean_ctor_set(v___x_2929_, 2, v___x_2908_);
lean_ctor_set(v___x_2929_, 3, v___x_2908_);
lean_ctor_set(v___x_2929_, 4, v___x_2908_);
lean_ctor_set(v___x_2929_, 5, v___x_2908_);
v___x_2930_ = 0;
v___x_2931_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2931_, 0, v___x_2929_);
lean_ctor_set(v___x_2931_, 1, v___x_2908_);
lean_ctor_set(v___x_2931_, 2, v___x_2908_);
lean_ctor_set_uint8(v___x_2931_, sizeof(void*)*3, v___x_2930_);
v___x_2932_ = lean_mk_empty_array_with_capacity(v___x_2705_);
v___x_2933_ = lean_array_push(v___x_2932_, v___x_2931_);
lean_inc(v_val_2894_);
if (v_isShared_2921_ == 0)
{
lean_ctor_set(v___x_2920_, 0, v_val_2894_);
v___x_2935_ = v___x_2920_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v_val_2894_);
v___x_2935_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
lean_object* v___x_2936_; 
v___x_2936_ = l_Lean_MessageData_hint(v___x_2925_, v___x_2933_, v___x_2935_, v___x_2908_, v___x_2566_, v___y_2832_, v___y_2833_);
lean_dec_ref(v___x_2933_);
if (lean_obj_tag(v___x_2936_) == 0)
{
lean_object* v_a_2937_; lean_object* v___x_2938_; 
v_a_2937_ = lean_ctor_get(v___x_2936_, 0);
lean_inc(v_a_2937_);
lean_dec_ref_known(v___x_2936_, 1);
v___x_2938_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2893_);
lean_ctor_set(v___x_2938_, 1, v_a_2937_);
v___y_2807_ = v_env_2837_;
v___y_2808_ = v_val_2834_;
v___y_2809_ = v___y_2827_;
v___y_2810_ = v___y_2828_;
v___y_2811_ = v___y_2829_;
v___y_2812_ = v___y_2830_;
v___y_2813_ = v___y_2831_;
v_msg_2814_ = v___x_2938_;
v___y_2815_ = v___y_2832_;
v___y_2816_ = v___y_2833_;
goto v___jp_2806_;
}
else
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2946_; 
lean_dec_ref_known(v___y_2830_, 1);
lean_dec_ref_known(v___x_2893_, 2);
lean_dec_ref(v_env_2837_);
lean_dec_ref_known(v___y_2828_, 1);
lean_dec(v_val_2834_);
lean_dec(v___y_2831_);
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v_a_2939_ = lean_ctor_get(v___x_2936_, 0);
v_isSharedCheck_2946_ = !lean_is_exclusive(v___x_2936_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2941_ = v___x_2936_;
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_a_2939_);
lean_dec(v___x_2936_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v_a_2939_);
v___x_2944_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
return v___x_2944_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_2916_);
lean_del_object(v___x_2897_);
lean_dec_ref(v___x_2882_);
v___y_2807_ = v_env_2837_;
v___y_2808_ = v_val_2834_;
v___y_2809_ = v___y_2827_;
v___y_2810_ = v___y_2828_;
v___y_2811_ = v___y_2829_;
v___y_2812_ = v___y_2830_;
v___y_2813_ = v___y_2831_;
v_msg_2814_ = v___x_2893_;
v___y_2815_ = v___y_2832_;
v___y_2816_ = v___y_2833_;
goto v___jp_2806_;
}
}
else
{
lean_object* v_a_2950_; lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_2957_; 
lean_dec(v___x_2914_);
lean_del_object(v___x_2897_);
lean_dec_ref_known(v___y_2830_, 1);
lean_dec_ref_known(v___x_2893_, 2);
lean_dec_ref(v___x_2882_);
lean_dec_ref(v_env_2837_);
lean_dec(v_val_2834_);
lean_dec_ref_known(v___y_2828_, 1);
lean_dec(v___y_2831_);
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v_a_2950_ = lean_ctor_get(v___x_2915_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2915_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2952_ = v___x_2915_;
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
else
{
lean_inc(v_a_2950_);
lean_dec(v___x_2915_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v___x_2955_; 
if (v_isShared_2953_ == 0)
{
v___x_2955_ = v___x_2952_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_a_2950_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_2882_);
lean_dec(v_val_2875_);
v___y_2807_ = v_env_2837_;
v___y_2808_ = v_val_2834_;
v___y_2809_ = v___y_2827_;
v___y_2810_ = v___y_2828_;
v___y_2811_ = v___y_2829_;
v___y_2812_ = v___y_2830_;
v___y_2813_ = v___y_2831_;
v_msg_2814_ = v___x_2893_;
v___y_2815_ = v___y_2832_;
v___y_2816_ = v___y_2833_;
goto v___jp_2806_;
}
}
else
{
lean_dec(v_val_2875_);
lean_dec_ref(v___x_2855_);
v___y_2752_ = v_env_2837_;
v___y_2753_ = v_val_2834_;
v___y_2754_ = v___y_2827_;
v___y_2755_ = v___y_2828_;
v___y_2756_ = v___y_2829_;
v___y_2757_ = v___y_2830_;
v___y_2758_ = v___y_2831_;
v___y_2759_ = v___y_2832_;
v___y_2760_ = v___y_2833_;
goto v___jp_2751_;
}
}
}
else
{
lean_dec(v___x_2846_);
v___y_2752_ = v_env_2837_;
v___y_2753_ = v_val_2834_;
v___y_2754_ = v___y_2827_;
v___y_2755_ = v___y_2828_;
v___y_2756_ = v___y_2829_;
v___y_2757_ = v___y_2830_;
v___y_2758_ = v___y_2831_;
v___y_2759_ = v___y_2832_;
v___y_2760_ = v___y_2833_;
goto v___jp_2751_;
}
}
}
}
else
{
lean_object* v_a_2960_; lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_2967_; 
lean_dec_ref_known(v___y_2828_, 1);
lean_dec(v_val_2834_);
lean_dec(v___y_2831_);
lean_dec(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v_a_2960_ = lean_ctor_get(v___x_2835_, 0);
v_isSharedCheck_2967_ = !lean_is_exclusive(v___x_2835_);
if (v_isSharedCheck_2967_ == 0)
{
v___x_2962_ = v___x_2835_;
v_isShared_2963_ = v_isSharedCheck_2967_;
goto v_resetjp_2961_;
}
else
{
lean_inc(v_a_2960_);
lean_dec(v___x_2835_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_2967_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v___x_2965_; 
if (v_isShared_2963_ == 0)
{
v___x_2965_ = v___x_2962_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2966_; 
v_reuseFailAlloc_2966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2966_, 0, v_a_2960_);
v___x_2965_ = v_reuseFailAlloc_2966_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
return v___x_2965_;
}
}
}
}
else
{
lean_dec(v___y_2831_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___y_2643_ = v___y_2827_;
v___y_2644_ = v___y_2828_;
v___y_2645_ = v___y_2829_;
v___y_2646_ = v___y_2830_;
v___y_2647_ = v___y_2832_;
v___y_2648_ = v___y_2833_;
goto v___jp_2642_;
}
}
v___jp_2968_:
{
lean_object* v___x_2976_; uint8_t v___x_2977_; 
lean_inc(v_declName_2570_);
v___x_2976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2976_, 0, v_declName_2570_);
v___x_2977_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(v_a_2975_, v___x_2976_);
lean_dec_ref_known(v___x_2976_, 1);
if (v___x_2977_ == 0)
{
v___y_2827_ = v___y_2970_;
v___y_2828_ = v_a_2975_;
v___y_2829_ = v___y_2971_;
v___y_2830_ = v___y_2973_;
v___y_2831_ = v___y_2974_;
v___y_2832_ = v___y_2969_;
v___y_2833_ = v___y_2972_;
goto v___jp_2826_;
}
else
{
lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v_a_2984_; lean_object* v___x_2986_; uint8_t v_isShared_2987_; uint8_t v_isSharedCheck_2991_; 
lean_dec(v_a_2975_);
lean_dec(v___y_2974_);
lean_dec(v___y_2973_);
lean_dec(v___y_2971_);
lean_dec(v___y_2970_);
lean_dec(v_stx_2571_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___x_2978_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2979_ = l_Lean_MessageData_ofConstName(v_declName_2570_, v___x_2701_);
v___x_2980_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2980_, 0, v___x_2978_);
lean_ctor_set(v___x_2980_, 1, v___x_2979_);
v___x_2981_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2982_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2982_, 0, v___x_2980_);
lean_ctor_set(v___x_2982_, 1, v___x_2981_);
v___x_2983_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2982_, v___y_2969_, v___y_2972_);
v_a_2984_ = lean_ctor_get(v___x_2983_, 0);
v_isSharedCheck_2991_ = !lean_is_exclusive(v___x_2983_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2986_ = v___x_2983_;
v_isShared_2987_ = v_isSharedCheck_2991_;
goto v_resetjp_2985_;
}
else
{
lean_inc(v_a_2984_);
lean_dec(v___x_2983_);
v___x_2986_ = lean_box(0);
v_isShared_2987_ = v_isSharedCheck_2991_;
goto v_resetjp_2985_;
}
v_resetjp_2985_:
{
lean_object* v___x_2989_; 
if (v_isShared_2987_ == 0)
{
v___x_2989_ = v___x_2986_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v_a_2984_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
v___jp_2992_:
{
if (lean_obj_tag(v___y_2994_) == 0)
{
lean_object* v___x_2999_; 
v___x_2999_ = lean_box(0);
v___y_2969_ = v___y_2997_;
v___y_2970_ = v_since_x3f_2996_;
v___y_2971_ = v___y_2993_;
v___y_2972_ = v___y_2998_;
v___y_2973_ = v___y_2994_;
v___y_2974_ = v___y_2995_;
v_a_2975_ = v___x_2999_;
goto v___jp_2968_;
}
else
{
lean_object* v_val_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
v_val_3000_ = lean_ctor_get(v___y_2994_, 0);
v___x_3001_ = lean_box(0);
lean_inc(v_val_3000_);
v___x_3002_ = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_val_3000_, v___x_3001_, v___y_2997_, v___y_2998_);
if (lean_obj_tag(v___x_3002_) == 0)
{
lean_object* v_a_3003_; lean_object* v___x_3004_; 
v_a_3003_ = lean_ctor_get(v___x_3002_, 0);
lean_inc(v_a_3003_);
lean_dec_ref_known(v___x_3002_, 1);
v___x_3004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3004_, 0, v_a_3003_);
v___y_2969_ = v___y_2997_;
v___y_2970_ = v_since_x3f_2996_;
v___y_2971_ = v___y_2993_;
v___y_2972_ = v___y_2998_;
v___y_2973_ = v___y_2994_;
v___y_2974_ = v___y_2995_;
v_a_2975_ = v___x_3004_;
goto v___jp_2968_;
}
else
{
lean_object* v_a_3005_; lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3012_; 
lean_dec_ref_known(v___y_2994_, 1);
lean_dec(v_since_x3f_2996_);
lean_dec(v___y_2995_);
lean_dec(v___y_2993_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v_a_3005_ = lean_ctor_get(v___x_3002_, 0);
v_isSharedCheck_3012_ = !lean_is_exclusive(v___x_3002_);
if (v_isSharedCheck_3012_ == 0)
{
v___x_3007_ = v___x_3002_;
v_isShared_3008_ = v_isSharedCheck_3012_;
goto v_resetjp_3006_;
}
else
{
lean_inc(v_a_3005_);
lean_dec(v___x_3002_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3012_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v___x_3010_; 
if (v_isShared_3008_ == 0)
{
v___x_3010_ = v___x_3007_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v_a_3005_);
v___x_3010_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
return v___x_3010_;
}
}
}
}
}
v___jp_3013_:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; uint8_t v___x_3022_; 
v___x_3020_ = lean_unsigned_to_nat(4u);
v___x_3021_ = l_Lean_Syntax_getArg(v_stx_2571_, v___x_3020_);
v___x_3022_ = l_Lean_Syntax_isNone(v___x_3021_);
if (v___x_3022_ == 0)
{
lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3023_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3021_);
v___x_3024_ = l_Lean_Syntax_matchesNull(v___x_3021_, v___x_3023_);
if (v___x_3024_ == 0)
{
lean_object* v___x_3025_; lean_object* v___x_3026_; 
lean_dec(v___x_3021_);
lean_dec(v_typeChanged_x3f_3017_);
lean_dec(v___y_3016_);
lean_dec(v___y_3015_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___x_3025_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3026_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3025_, v___y_3018_, v___y_3019_);
return v___x_3026_;
}
else
{
lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3027_ = l_Lean_Syntax_getArg(v___x_3021_, v___y_3014_);
lean_dec(v___x_3021_);
v___x_3028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3028_, 0, v___x_3027_);
v___y_2993_ = v___y_3015_;
v___y_2994_ = v___y_3016_;
v___y_2995_ = v_typeChanged_x3f_3017_;
v_since_x3f_2996_ = v___x_3028_;
v___y_2997_ = v___y_3018_;
v___y_2998_ = v___y_3019_;
goto v___jp_2992_;
}
}
else
{
lean_object* v___x_3029_; 
lean_dec(v___x_3021_);
v___x_3029_ = lean_box(0);
v___y_2993_ = v___y_3015_;
v___y_2994_ = v___y_3016_;
v___y_2995_ = v_typeChanged_x3f_3017_;
v_since_x3f_2996_ = v___x_3029_;
v___y_2997_ = v___y_3018_;
v___y_2998_ = v___y_3019_;
goto v___jp_2992_;
}
}
v___jp_3030_:
{
lean_object* v___x_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; 
v___x_3035_ = lean_unsigned_to_nat(3u);
v___x_3036_ = l_Lean_Syntax_getArg(v_stx_2571_, v___x_3035_);
v___x_3037_ = l_Lean_Syntax_isNone(v___x_3036_);
if (v___x_3037_ == 0)
{
uint8_t v___x_3038_; 
lean_inc(v___x_3036_);
v___x_3038_ = l_Lean_Syntax_matchesNull(v___x_3036_, v___x_2705_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
lean_dec(v___x_3036_);
lean_dec(v_text_x3f_3032_);
lean_dec(v___y_3031_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___x_3039_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3040_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3039_, v___y_3033_, v___y_3034_);
return v___x_3040_;
}
else
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3041_ = l_Lean_Syntax_getArg(v___x_3036_, v___x_2704_);
lean_dec(v___x_3036_);
v___x_3042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3041_);
v___y_3014_ = v___x_3035_;
v___y_3015_ = v_text_x3f_3032_;
v___y_3016_ = v___y_3031_;
v_typeChanged_x3f_3017_ = v___x_3042_;
v___y_3018_ = v___y_3033_;
v___y_3019_ = v___y_3034_;
goto v___jp_3013_;
}
}
else
{
lean_object* v___x_3043_; 
lean_dec(v___x_3036_);
v___x_3043_ = lean_box(0);
v___y_3014_ = v___x_3035_;
v___y_3015_ = v_text_x3f_3032_;
v___y_3016_ = v___y_3031_;
v_typeChanged_x3f_3017_ = v___x_3043_;
v___y_3018_ = v___y_3033_;
v___y_3019_ = v___y_3034_;
goto v___jp_3013_;
}
}
v___jp_3044_:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; uint8_t v___x_3050_; 
v___x_3048_ = lean_unsigned_to_nat(2u);
v___x_3049_ = l_Lean_Syntax_getArg(v_stx_2571_, v___x_3048_);
v___x_3050_ = l_Lean_Syntax_isNone(v___x_3049_);
if (v___x_3050_ == 0)
{
uint8_t v___x_3051_; 
lean_inc(v___x_3049_);
v___x_3051_ = l_Lean_Syntax_matchesNull(v___x_3049_, v___x_2705_);
if (v___x_3051_ == 0)
{
lean_object* v___x_3052_; lean_object* v___x_3053_; 
lean_dec(v___x_3049_);
lean_dec(v_id_x3f_3045_);
lean_dec(v_stx_2571_);
lean_dec(v_declName_2570_);
lean_dec_ref(v___x_2568_);
lean_dec(v___x_2567_);
lean_dec_ref(v___f_2565_);
v___x_3052_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3053_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3052_, v___y_3046_, v___y_3047_);
return v___x_3053_;
}
else
{
lean_object* v___x_3054_; lean_object* v___x_3055_; 
v___x_3054_ = l_Lean_Syntax_getArg(v___x_3049_, v___x_2704_);
lean_dec(v___x_3049_);
v___x_3055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3055_, 0, v___x_3054_);
v___y_3031_ = v_id_x3f_3045_;
v_text_x3f_3032_ = v___x_3055_;
v___y_3033_ = v___y_3046_;
v___y_3034_ = v___y_3047_;
goto v___jp_3030_;
}
}
else
{
lean_object* v___x_3056_; 
lean_dec(v___x_3049_);
v___x_3056_ = lean_box(0);
v___y_3031_ = v_id_x3f_3045_;
v_text_x3f_3032_ = v___x_3056_;
v___y_3033_ = v___y_3046_;
v___y_3034_ = v___y_3047_;
goto v___jp_3030_;
}
}
}
v___jp_2575_:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2579_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2579_, 0, v___y_2577_);
lean_ctor_set(v___x_2579_, 1, v___y_2576_);
lean_ctor_set(v___x_2579_, 2, v___y_2578_);
v___x_2580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2580_, 0, v___x_2579_);
return v___x_2580_;
}
v___jp_2581_:
{
if (lean_obj_tag(v___y_2584_) == 0)
{
lean_object* v___x_2587_; 
v___x_2587_ = l_Lean_Linter_mkSinceHint(v_stx_2571_, v___y_2585_, v___y_2586_);
if (lean_obj_tag(v___x_2587_) == 0)
{
lean_object* v_a_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
v_a_2588_ = lean_ctor_get(v___x_2587_, 0);
lean_inc(v_a_2588_);
lean_dec_ref_known(v___x_2587_, 1);
v___x_2589_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2590_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2589_);
lean_ctor_set(v___x_2590_, 1, v_a_2588_);
v___x_2591_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2590_, v___y_2585_, v___y_2586_);
if (lean_obj_tag(v___x_2591_) == 0)
{
lean_dec_ref_known(v___x_2591_, 1);
v___y_2576_ = v___y_2582_;
v___y_2577_ = v___y_2583_;
v___y_2578_ = v___y_2584_;
goto v___jp_2575_;
}
else
{
lean_object* v_a_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2599_; 
lean_dec(v___y_2583_);
lean_dec(v___y_2582_);
v_a_2592_ = lean_ctor_get(v___x_2591_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2591_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2594_ = v___x_2591_;
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_a_2592_);
lean_dec(v___x_2591_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2597_; 
if (v_isShared_2595_ == 0)
{
v___x_2597_ = v___x_2594_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v_a_2592_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
}
}
else
{
lean_object* v_a_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2607_; 
lean_dec(v___y_2583_);
lean_dec(v___y_2582_);
v_a_2600_ = lean_ctor_get(v___x_2587_, 0);
v_isSharedCheck_2607_ = !lean_is_exclusive(v___x_2587_);
if (v_isSharedCheck_2607_ == 0)
{
v___x_2602_ = v___x_2587_;
v_isShared_2603_ = v_isSharedCheck_2607_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_a_2600_);
lean_dec(v___x_2587_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2607_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2605_; 
if (v_isShared_2603_ == 0)
{
v___x_2605_ = v___x_2602_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v_a_2600_);
v___x_2605_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
return v___x_2605_;
}
}
}
}
else
{
lean_dec(v_stx_2571_);
v___y_2576_ = v___y_2582_;
v___y_2577_ = v___y_2583_;
v___y_2578_ = v___y_2584_;
goto v___jp_2575_;
}
}
v___jp_2608_:
{
if (lean_obj_tag(v___y_2613_) == 0)
{
if (lean_obj_tag(v___y_2609_) == 0)
{
lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2615_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2616_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2615_, v___y_2612_, v___y_2610_);
if (lean_obj_tag(v___x_2616_) == 0)
{
lean_dec_ref_known(v___x_2616_, 1);
v___y_2582_ = v___y_2609_;
v___y_2583_ = v___y_2611_;
v___y_2584_ = v___y_2614_;
v___y_2585_ = v___y_2612_;
v___y_2586_ = v___y_2610_;
goto v___jp_2581_;
}
else
{
lean_object* v_a_2617_; lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2624_; 
lean_dec(v___y_2614_);
lean_dec(v___y_2611_);
lean_dec(v_stx_2571_);
v_a_2617_ = lean_ctor_get(v___x_2616_, 0);
v_isSharedCheck_2624_ = !lean_is_exclusive(v___x_2616_);
if (v_isSharedCheck_2624_ == 0)
{
v___x_2619_ = v___x_2616_;
v_isShared_2620_ = v_isSharedCheck_2624_;
goto v_resetjp_2618_;
}
else
{
lean_inc(v_a_2617_);
lean_dec(v___x_2616_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2624_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
lean_object* v___x_2622_; 
if (v_isShared_2620_ == 0)
{
v___x_2622_ = v___x_2619_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v_a_2617_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
return v___x_2622_;
}
}
}
}
else
{
v___y_2582_ = v___y_2609_;
v___y_2583_ = v___y_2611_;
v___y_2584_ = v___y_2614_;
v___y_2585_ = v___y_2612_;
v___y_2586_ = v___y_2610_;
goto v___jp_2581_;
}
}
else
{
lean_dec_ref_known(v___y_2613_, 1);
v___y_2582_ = v___y_2609_;
v___y_2583_ = v___y_2611_;
v___y_2584_ = v___y_2614_;
v___y_2585_ = v___y_2612_;
v___y_2586_ = v___y_2610_;
goto v___jp_2581_;
}
}
v___jp_2625_:
{
if (lean_obj_tag(v___y_2626_) == 0)
{
lean_object* v___x_2632_; 
v___x_2632_ = lean_box(0);
v___y_2609_ = v___y_2631_;
v___y_2610_ = v___y_2627_;
v___y_2611_ = v___y_2628_;
v___y_2612_ = v___y_2630_;
v___y_2613_ = v___y_2629_;
v___y_2614_ = v___x_2632_;
goto v___jp_2608_;
}
else
{
lean_object* v_val_2633_; lean_object* v___x_2635_; uint8_t v_isShared_2636_; uint8_t v_isSharedCheck_2641_; 
v_val_2633_ = lean_ctor_get(v___y_2626_, 0);
v_isSharedCheck_2641_ = !lean_is_exclusive(v___y_2626_);
if (v_isSharedCheck_2641_ == 0)
{
v___x_2635_ = v___y_2626_;
v_isShared_2636_ = v_isSharedCheck_2641_;
goto v_resetjp_2634_;
}
else
{
lean_inc(v_val_2633_);
lean_dec(v___y_2626_);
v___x_2635_ = lean_box(0);
v_isShared_2636_ = v_isSharedCheck_2641_;
goto v_resetjp_2634_;
}
v_resetjp_2634_:
{
lean_object* v___x_2637_; lean_object* v___x_2639_; 
v___x_2637_ = l_Lean_TSyntax_getString(v_val_2633_);
lean_dec(v_val_2633_);
if (v_isShared_2636_ == 0)
{
lean_ctor_set(v___x_2635_, 0, v___x_2637_);
v___x_2639_ = v___x_2635_;
goto v_reusejp_2638_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v___x_2637_);
v___x_2639_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2638_;
}
v_reusejp_2638_:
{
v___y_2609_ = v___y_2631_;
v___y_2610_ = v___y_2627_;
v___y_2611_ = v___y_2628_;
v___y_2612_ = v___y_2630_;
v___y_2613_ = v___y_2629_;
v___y_2614_ = v___x_2639_;
goto v___jp_2608_;
}
}
}
}
v___jp_2642_:
{
if (lean_obj_tag(v___y_2645_) == 0)
{
lean_object* v___x_2649_; 
v___x_2649_ = lean_box(0);
v___y_2626_ = v___y_2643_;
v___y_2627_ = v___y_2648_;
v___y_2628_ = v___y_2644_;
v___y_2629_ = v___y_2646_;
v___y_2630_ = v___y_2647_;
v___y_2631_ = v___x_2649_;
goto v___jp_2625_;
}
else
{
lean_object* v_val_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2658_; 
v_val_2650_ = lean_ctor_get(v___y_2645_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v___y_2645_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2652_ = v___y_2645_;
v_isShared_2653_ = v_isSharedCheck_2658_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_val_2650_);
lean_dec(v___y_2645_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2658_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v___x_2654_; lean_object* v___x_2656_; 
v___x_2654_ = l_Lean_TSyntax_getString(v_val_2650_);
lean_dec(v_val_2650_);
if (v_isShared_2653_ == 0)
{
lean_ctor_set(v___x_2652_, 0, v___x_2654_);
v___x_2656_ = v___x_2652_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2654_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
v___y_2626_ = v___y_2643_;
v___y_2627_ = v___y_2648_;
v___y_2628_ = v___y_2644_;
v___y_2629_ = v___y_2646_;
v___y_2630_ = v___y_2647_;
v___y_2631_ = v___x_2656_;
goto v___jp_2625_;
}
}
}
}
v___jp_2659_:
{
lean_object* v_type_2669_; lean_object* v_type_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; 
v_type_2669_ = lean_ctor_get(v___y_2661_, 2);
lean_inc_ref(v_type_2669_);
lean_dec_ref(v___y_2661_);
v_type_2670_ = lean_ctor_get(v___y_2663_, 2);
lean_inc_ref(v_type_2670_);
lean_dec_ref(v___y_2663_);
v___x_2671_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2672_ = l_Lean_indentExpr(v_type_2669_);
v___x_2673_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2671_);
lean_ctor_set(v___x_2673_, 1, v___x_2672_);
v___x_2674_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2675_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2675_, 0, v___x_2673_);
lean_ctor_set(v___x_2675_, 1, v___x_2674_);
v___x_2676_ = l_Lean_indentExpr(v_type_2670_);
v___x_2677_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2677_, 0, v___x_2675_);
lean_ctor_set(v___x_2677_, 1, v___x_2676_);
v___x_2678_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2679_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2679_, 0, v___x_2677_);
lean_ctor_set(v___x_2679_, 1, v___x_2678_);
v___x_2680_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2679_);
lean_ctor_set(v___x_2680_, 1, v_hint_2666_);
v___x_2681_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2680_, v___y_2667_, v___y_2668_);
if (lean_obj_tag(v___x_2681_) == 0)
{
lean_dec_ref_known(v___x_2681_, 1);
v___y_2643_ = v___y_2660_;
v___y_2644_ = v___y_2662_;
v___y_2645_ = v___y_2664_;
v___y_2646_ = v___y_2665_;
v___y_2647_ = v___y_2667_;
v___y_2648_ = v___y_2668_;
goto v___jp_2642_;
}
else
{
lean_object* v_a_2682_; lean_object* v___x_2684_; uint8_t v_isShared_2685_; uint8_t v_isSharedCheck_2689_; 
lean_dec(v___y_2665_);
lean_dec(v___y_2664_);
lean_dec(v___y_2662_);
lean_dec(v___y_2660_);
lean_dec(v_stx_2571_);
v_a_2682_ = lean_ctor_get(v___x_2681_, 0);
v_isSharedCheck_2689_ = !lean_is_exclusive(v___x_2681_);
if (v_isSharedCheck_2689_ == 0)
{
v___x_2684_ = v___x_2681_;
v_isShared_2685_ = v_isSharedCheck_2689_;
goto v_resetjp_2683_;
}
else
{
lean_inc(v_a_2682_);
lean_dec(v___x_2681_);
v___x_2684_ = lean_box(0);
v_isShared_2685_ = v_isSharedCheck_2689_;
goto v_resetjp_2683_;
}
v_resetjp_2683_:
{
lean_object* v___x_2687_; 
if (v_isShared_2685_ == 0)
{
v___x_2687_ = v___x_2684_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v_a_2682_);
v___x_2687_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
return v___x_2687_;
}
}
}
}
v___jp_2690_:
{
lean_object* v___x_2699_; 
v___x_2699_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___y_2660_ = v___y_2691_;
v___y_2661_ = v___y_2693_;
v___y_2662_ = v___y_2694_;
v___y_2663_ = v___y_2695_;
v___y_2664_ = v___y_2696_;
v___y_2665_ = v___y_2698_;
v_hint_2666_ = v___x_2699_;
v___y_2667_ = v___y_2697_;
v___y_2668_ = v___y_2692_;
goto v___jp_2659_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v___x_3065_, lean_object* v___x_3066_, lean_object* v___f_3067_, lean_object* v___x_3068_, lean_object* v___x_3069_, lean_object* v___x_3070_, lean_object* v_a_3071_, lean_object* v_declName_3072_, lean_object* v_stx_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_){
_start:
{
uint8_t v___x_48578__boxed_3077_; lean_object* v_res_3078_; 
v___x_48578__boxed_3077_ = lean_unbox(v___x_3068_);
v_res_3078_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v___x_3065_, v___x_3066_, v___f_3067_, v___x_48578__boxed_3077_, v___x_3069_, v___x_3070_, v_a_3071_, v_declName_3072_, v_stx_3073_, v___y_3074_, v___y_3075_);
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3074_);
lean_dec_ref(v_a_3071_);
return v_res_3078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_3096_; lean_object* v___f_3097_; lean_object* v___f_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; uint8_t v___x_3103_; lean_object* v___x_3104_; 
v___f_3096_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3097_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3098_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3099_ = lean_box(1);
v___x_3100_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3101_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3102_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3103_ = 0;
v___x_3104_ = l_Lean_registerParametricAttributeExt___redArg(v___x_3102_, v___x_3103_, v___f_3096_, v___x_3103_);
if (lean_obj_tag(v___x_3104_) == 0)
{
lean_object* v_a_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___f_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v_a_3105_ = lean_ctor_get(v___x_3104_, 0);
lean_inc_n(v_a_3105_, 2);
lean_dec_ref_known(v___x_3104_, 1);
v___x_3106_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3107_ = lean_box(v___x_3103_);
v___f_3108_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed), 12, 7);
lean_closure_set(v___f_3108_, 0, v___x_3101_);
lean_closure_set(v___f_3108_, 1, v___x_3106_);
lean_closure_set(v___f_3108_, 2, v___f_3097_);
lean_closure_set(v___f_3108_, 3, v___x_3107_);
lean_closure_set(v___f_3108_, 4, v___x_3099_);
lean_closure_set(v___f_3108_, 5, v___x_3100_);
lean_closure_set(v___f_3108_, 6, v_a_3105_);
v___x_3109_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3110_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3110_, 0, v___x_3109_);
lean_ctor_set(v___x_3110_, 1, v___f_3108_);
lean_ctor_set(v___x_3110_, 2, v___f_3098_);
lean_ctor_set(v___x_3110_, 3, v___f_3096_);
lean_ctor_set_uint8(v___x_3110_, sizeof(void*)*4, v___x_3103_);
v___x_3111_ = l_Lean_registerParametricAttributeForExt___redArg(v___x_3110_, v_a_3105_);
return v___x_3111_;
}
else
{
lean_object* v_a_3112_; lean_object* v___x_3114_; uint8_t v_isShared_3115_; uint8_t v_isSharedCheck_3119_; 
v_a_3112_ = lean_ctor_get(v___x_3104_, 0);
v_isSharedCheck_3119_ = !lean_is_exclusive(v___x_3104_);
if (v_isSharedCheck_3119_ == 0)
{
v___x_3114_ = v___x_3104_;
v_isShared_3115_ = v_isSharedCheck_3119_;
goto v_resetjp_3113_;
}
else
{
lean_inc(v_a_3112_);
lean_dec(v___x_3104_);
v___x_3114_ = lean_box(0);
v_isShared_3115_ = v_isSharedCheck_3119_;
goto v_resetjp_3113_;
}
v_resetjp_3113_:
{
lean_object* v___x_3117_; 
if (v_isShared_3115_ == 0)
{
v___x_3117_ = v___x_3114_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v_a_3112_);
v___x_3117_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
return v___x_3117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_a_3120_){
_start:
{
lean_object* v_res_3121_; 
v_res_3121_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
return v_res_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_3122_, lean_object* v_msg_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_){
_start:
{
lean_object* v___x_3127_; 
v___x_3127_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_3123_, v___y_3124_, v___y_3125_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_3128_, lean_object* v_msg_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_){
_start:
{
lean_object* v_res_3133_; 
v_res_3133_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(v_00_u03b1_3128_, v_msg_3129_, v___y_3130_, v___y_3131_);
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
return v_res_3133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object* v_00_u03b2_3134_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg(){
_start:
{
lean_object* v___x_3137_; 
v___x_3137_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v___dummy_3138_){
_start:
{
lean_object* v_res_3139_; 
v_res_3139_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
return v_res_3139_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_3140_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(lean_object* v_o_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_){
_start:
{
lean_object* v___x_3146_; 
v___x_3146_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_3142_, v___y_3144_);
return v___x_3146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___boxed(lean_object* v_o_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
lean_object* v_res_3151_; 
v_res_3151_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(v_o_3147_, v___y_3148_, v___y_3149_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object* v_00_u03b2_3152_, lean_object* v_m_3153_, lean_object* v_a_3154_){
_start:
{
lean_object* v___x_3155_; 
v___x_3155_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_3153_, v_a_3154_);
return v___x_3155_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object* v_00_u03b2_3156_, lean_object* v_m_3157_, lean_object* v_a_3158_){
_start:
{
lean_object* v_res_3159_; 
v_res_3159_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(v_00_u03b2_3156_, v_m_3157_, v_a_3158_);
lean_dec(v_a_3158_);
lean_dec_ref(v_m_3157_);
return v_res_3159_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object* v_00_u03b2_3160_, lean_object* v_x_3161_, lean_object* v_x_3162_){
_start:
{
uint8_t v___x_3163_; 
v___x_3163_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_3161_, v_x_3162_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object* v_00_u03b2_3164_, lean_object* v_x_3165_, lean_object* v_x_3166_){
_start:
{
uint8_t v_res_3167_; lean_object* v_r_3168_; 
v_res_3167_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(v_00_u03b2_3164_, v_x_3165_, v_x_3166_);
lean_dec_ref(v_x_3166_);
lean_dec_ref(v_x_3165_);
v_r_3168_ = lean_box(v_res_3167_);
return v_r_3168_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(lean_object* v_00_u03b2_3169_, lean_object* v_a_3170_, lean_object* v_x_3171_){
_start:
{
lean_object* v___x_3172_; 
v___x_3172_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_3170_, v_x_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___boxed(lean_object* v_00_u03b2_3173_, lean_object* v_a_3174_, lean_object* v_x_3175_){
_start:
{
lean_object* v_res_3176_; 
v_res_3176_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(v_00_u03b2_3173_, v_a_3174_, v_x_3175_);
lean_dec(v_x_3175_);
lean_dec(v_a_3174_);
return v_res_3176_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object* v_00_u03b4_3177_, lean_object* v_t_3178_, lean_object* v_k_3179_){
_start:
{
lean_object* v___x_3180_; 
v___x_3180_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___redArg(v_t_3178_, v_k_3179_);
return v___x_3180_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object* v_00_u03b4_3181_, lean_object* v_t_3182_, lean_object* v_k_3183_){
_start:
{
lean_object* v_res_3184_; 
v_res_3184_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v_00_u03b4_3181_, v_t_3182_, v_k_3183_);
lean_dec(v_k_3183_);
lean_dec(v_t_3182_);
return v_res_3184_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(lean_object* v_00_u03b2_3185_, lean_object* v_x_3186_, size_t v_x_3187_, lean_object* v_x_3188_){
_start:
{
uint8_t v___x_3189_; 
v___x_3189_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_3186_, v_x_3187_, v_x_3188_);
return v___x_3189_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___boxed(lean_object* v_00_u03b2_3190_, lean_object* v_x_3191_, lean_object* v_x_3192_, lean_object* v_x_3193_){
_start:
{
size_t v_x_49843__boxed_3194_; uint8_t v_res_3195_; lean_object* v_r_3196_; 
v_x_49843__boxed_3194_ = lean_unbox_usize(v_x_3192_);
lean_dec(v_x_3192_);
v_res_3195_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(v_00_u03b2_3190_, v_x_3191_, v_x_49843__boxed_3194_, v_x_3193_);
lean_dec_ref(v_x_3193_);
lean_dec_ref(v_x_3191_);
v_r_3196_ = lean_box(v_res_3195_);
return v_r_3196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23(lean_object* v_givenName_3197_, lean_object* v_auxDeclToFullName_3198_, lean_object* v___x_3199_, lean_object* v_givenNameView_3200_, lean_object* v_as_3201_, lean_object* v_i_3202_, lean_object* v_a_3203_){
_start:
{
lean_object* v___x_3204_; 
v___x_3204_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___redArg(v_givenName_3197_, v_auxDeclToFullName_3198_, v___x_3199_, v_givenNameView_3200_, v_as_3201_, v_i_3202_);
return v___x_3204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23___boxed(lean_object* v_givenName_3205_, lean_object* v_auxDeclToFullName_3206_, lean_object* v___x_3207_, lean_object* v_givenNameView_3208_, lean_object* v_as_3209_, lean_object* v_i_3210_, lean_object* v_a_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__23(v_givenName_3205_, v_auxDeclToFullName_3206_, v___x_3207_, v_givenNameView_3208_, v_as_3209_, v_i_3210_, v_a_3211_);
lean_dec_ref(v_as_3209_);
lean_dec(v_auxDeclToFullName_3206_);
lean_dec(v_givenName_3205_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26(lean_object* v_localDecl_x3f_3213_, lean_object* v_givenName_3214_, lean_object* v_as_3215_, lean_object* v_i_3216_, lean_object* v_a_3217_){
_start:
{
lean_object* v___x_3218_; 
v___x_3218_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___redArg(v_localDecl_x3f_3213_, v_givenName_3214_, v_as_3215_, v_i_3216_);
return v___x_3218_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26___boxed(lean_object* v_localDecl_x3f_3219_, lean_object* v_givenName_3220_, lean_object* v_as_3221_, lean_object* v_i_3222_, lean_object* v_a_3223_){
_start:
{
lean_object* v_res_3224_; 
v_res_3224_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__26(v_localDecl_x3f_3219_, v_givenName_3220_, v_as_3221_, v_i_3222_, v_a_3223_);
lean_dec_ref(v_as_3221_);
lean_dec(v_givenName_3220_);
lean_dec(v_localDecl_x3f_3219_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33(lean_object* v_n_u2080_3225_, lean_object* v_filter_3226_, lean_object* v_view_x3f_3227_, lean_object* v_inst_3228_, lean_object* v_R_3229_, lean_object* v_a_3230_, lean_object* v_b_3231_, lean_object* v_c_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_){
_start:
{
lean_object* v___x_3238_; 
v___x_3238_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___redArg(v_n_u2080_3225_, v_filter_3226_, v_view_x3f_3227_, v_a_3230_, v_b_3231_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_);
return v___x_3238_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33___boxed(lean_object* v_n_u2080_3239_, lean_object* v_filter_3240_, lean_object* v_view_x3f_3241_, lean_object* v_inst_3242_, lean_object* v_R_3243_, lean_object* v_a_3244_, lean_object* v_b_3245_, lean_object* v_c_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_){
_start:
{
lean_object* v_res_3252_; 
v_res_3252_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__33(v_n_u2080_3239_, v_filter_3240_, v_view_x3f_3241_, v_inst_3242_, v_R_3243_, v_a_3244_, v_b_3245_, v_c_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_);
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec(v___y_3248_);
lean_dec_ref(v___y_3247_);
lean_dec(v_n_u2080_3239_);
return v_res_3252_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object* v_00_u03b2_3253_, lean_object* v_keys_3254_, lean_object* v_vals_3255_, lean_object* v_heq_3256_, lean_object* v_i_3257_, lean_object* v_k_3258_){
_start:
{
uint8_t v___x_3259_; 
v___x_3259_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_3254_, v_i_3257_, v_k_3258_);
return v___x_3259_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object* v_00_u03b2_3260_, lean_object* v_keys_3261_, lean_object* v_vals_3262_, lean_object* v_heq_3263_, lean_object* v_i_3264_, lean_object* v_k_3265_){
_start:
{
uint8_t v_res_3266_; lean_object* v_r_3267_; 
v_res_3266_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(v_00_u03b2_3260_, v_keys_3261_, v_vals_3262_, v_heq_3263_, v_i_3264_, v_k_3265_);
lean_dec_ref(v_k_3265_);
lean_dec_ref(v_vals_3262_);
lean_dec_ref(v_keys_3261_);
v_r_3267_ = lean_box(v_res_3266_);
return v_r_3267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27(lean_object* v_givenName_3268_, lean_object* v_auxDeclToFullName_3269_, lean_object* v___x_3270_, lean_object* v_givenNameView_3271_, lean_object* v_as_3272_, lean_object* v_i_3273_, lean_object* v_a_3274_){
_start:
{
lean_object* v___x_3275_; 
v___x_3275_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___redArg(v_givenName_3268_, v_auxDeclToFullName_3269_, v___x_3270_, v_givenNameView_3271_, v_as_3272_, v_i_3273_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27___boxed(lean_object* v_givenName_3276_, lean_object* v_auxDeclToFullName_3277_, lean_object* v___x_3278_, lean_object* v_givenNameView_3279_, lean_object* v_as_3280_, lean_object* v_i_3281_, lean_object* v_a_3282_){
_start:
{
lean_object* v_res_3283_; 
v_res_3283_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__21_spec__24_spec__27(v_givenName_3276_, v_auxDeclToFullName_3277_, v___x_3278_, v_givenNameView_3279_, v_as_3280_, v_i_3281_, v_a_3282_);
lean_dec_ref(v_as_3280_);
lean_dec(v_auxDeclToFullName_3277_);
lean_dec(v_givenName_3276_);
return v_res_3283_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31(lean_object* v_localDecl_x3f_3284_, lean_object* v_givenName_3285_, lean_object* v_as_3286_, lean_object* v_i_3287_, lean_object* v_a_3288_){
_start:
{
lean_object* v___x_3289_; 
v___x_3289_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___redArg(v_localDecl_x3f_3284_, v_givenName_3285_, v_as_3286_, v_i_3287_);
return v___x_3289_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31___boxed(lean_object* v_localDecl_x3f_3290_, lean_object* v_givenName_3291_, lean_object* v_as_3292_, lean_object* v_i_3293_, lean_object* v_a_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__22_spec__27_spec__31(v_localDecl_x3f_3290_, v_givenName_3291_, v_as_3292_, v_i_3293_, v_a_3294_);
lean_dec_ref(v_as_3292_);
lean_dec(v_givenName_3291_);
lean_dec(v_localDecl_x3f_3290_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40(lean_object* v_opt_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_){
_start:
{
lean_object* v___x_3302_; 
v___x_3302_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___redArg(v_opt_3296_, v___y_3299_);
return v___x_3302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40___boxed(lean_object* v_opt_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v_res_3309_; 
v_res_3309_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__40(v_opt_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
lean_dec(v___y_3307_);
lean_dec_ref(v___y_3306_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec_ref(v_opt_3303_);
return v_res_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46(lean_object* v_opt_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_){
_start:
{
lean_object* v___x_3316_; 
v___x_3316_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___redArg(v_opt_3310_, v___y_3313_);
return v___x_3316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46___boxed(lean_object* v_opt_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_){
_start:
{
lean_object* v_res_3323_; 
v_res_3323_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__28_spec__37_spec__43_spec__46(v_opt_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_);
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec_ref(v_opt_3317_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg___lam__0(lean_object* v_declName_3324_, lean_object* v_entry_3325_, lean_object* v_inst_3326_, lean_object* v_inst_3327_, lean_object* v_inst_3328_, lean_object* v_env_3329_){
_start:
{
lean_object* v___x_3330_; lean_object* v___x_3331_; 
v___x_3330_ = l_Lean_Linter_deprecatedAttr;
v___x_3331_ = l_Lean_ParametricAttribute_setParam___redArg(v___x_3330_, v_env_3329_, v_declName_3324_, v_entry_3325_);
if (lean_obj_tag(v___x_3331_) == 0)
{
lean_object* v_a_3332_; lean_object* v___x_3334_; uint8_t v_isShared_3335_; uint8_t v_isSharedCheck_3341_; 
lean_dec_ref(v_inst_3328_);
v_a_3332_ = lean_ctor_get(v___x_3331_, 0);
v_isSharedCheck_3341_ = !lean_is_exclusive(v___x_3331_);
if (v_isSharedCheck_3341_ == 0)
{
v___x_3334_ = v___x_3331_;
v_isShared_3335_ = v_isSharedCheck_3341_;
goto v_resetjp_3333_;
}
else
{
lean_inc(v_a_3332_);
lean_dec(v___x_3331_);
v___x_3334_ = lean_box(0);
v_isShared_3335_ = v_isSharedCheck_3341_;
goto v_resetjp_3333_;
}
v_resetjp_3333_:
{
lean_object* v___x_3337_; 
if (v_isShared_3335_ == 0)
{
lean_ctor_set_tag(v___x_3334_, 3);
v___x_3337_ = v___x_3334_;
goto v_reusejp_3336_;
}
else
{
lean_object* v_reuseFailAlloc_3340_; 
v_reuseFailAlloc_3340_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3340_, 0, v_a_3332_);
v___x_3337_ = v_reuseFailAlloc_3340_;
goto v_reusejp_3336_;
}
v_reusejp_3336_:
{
lean_object* v___x_3338_; lean_object* v___x_3339_; 
v___x_3338_ = l_Lean_MessageData_ofFormat(v___x_3337_);
v___x_3339_ = l_Lean_throwError___redArg(v_inst_3326_, v_inst_3327_, v___x_3338_);
return v___x_3339_;
}
}
}
else
{
lean_object* v_a_3342_; lean_object* v___x_3343_; 
lean_dec_ref(v_inst_3327_);
lean_dec_ref(v_inst_3326_);
v_a_3342_ = lean_ctor_get(v___x_3331_, 0);
lean_inc(v_a_3342_);
lean_dec_ref_known(v___x_3331_, 1);
v___x_3343_ = l_Lean_setEnv___redArg(v_inst_3328_, v_a_3342_);
return v___x_3343_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg(lean_object* v_inst_3344_, lean_object* v_inst_3345_, lean_object* v_inst_3346_, lean_object* v_declName_3347_, lean_object* v_entry_3348_){
_start:
{
lean_object* v_toBind_3349_; lean_object* v_getEnv_3350_; lean_object* v___f_3351_; lean_object* v___x_3352_; 
v_toBind_3349_ = lean_ctor_get(v_inst_3344_, 1);
lean_inc(v_toBind_3349_);
v_getEnv_3350_ = lean_ctor_get(v_inst_3345_, 0);
lean_inc(v_getEnv_3350_);
v___f_3351_ = lean_alloc_closure((void*)(l_Lean_Linter_setDeprecated___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3351_, 0, v_declName_3347_);
lean_closure_set(v___f_3351_, 1, v_entry_3348_);
lean_closure_set(v___f_3351_, 2, v_inst_3344_);
lean_closure_set(v___f_3351_, 3, v_inst_3346_);
lean_closure_set(v___f_3351_, 4, v_inst_3345_);
v___x_3352_ = lean_apply_4(v_toBind_3349_, lean_box(0), lean_box(0), v_getEnv_3350_, v___f_3351_);
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated(lean_object* v_m_3353_, lean_object* v_inst_3354_, lean_object* v_inst_3355_, lean_object* v_inst_3356_, lean_object* v_declName_3357_, lean_object* v_entry_3358_){
_start:
{
lean_object* v___x_3359_; 
v___x_3359_ = l_Lean_Linter_setDeprecated___redArg(v_inst_3354_, v_inst_3355_, v_inst_3356_, v_declName_3357_, v_entry_3358_);
return v___x_3359_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_isDeprecated(lean_object* v_env_3360_, lean_object* v_declName_3361_){
_start:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3362_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3363_ = l_Lean_Linter_deprecatedAttr;
v___x_3364_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3360_, v_declName_3361_);
v___x_3365_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3362_, v___x_3363_, v_env_3360_, v_declName_3361_, v___x_3364_);
lean_dec(v___x_3364_);
if (lean_obj_tag(v___x_3365_) == 0)
{
uint8_t v___x_3366_; 
v___x_3366_ = 0;
return v___x_3366_;
}
else
{
uint8_t v___x_3367_; 
lean_dec_ref_known(v___x_3365_, 1);
v___x_3367_ = 1;
return v___x_3367_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_isDeprecated___boxed(lean_object* v_env_3368_, lean_object* v_declName_3369_){
_start:
{
uint8_t v_res_3370_; lean_object* v_r_3371_; 
v_res_3370_ = l_Lean_Linter_isDeprecated(v_env_3368_, v_declName_3369_);
v_r_3371_ = lean_box(v_res_3370_);
return v_r_3371_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning___lam__0(lean_object* v_x_3372_){
_start:
{
lean_object* v___x_3373_; uint8_t v___x_3374_; 
v___x_3373_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3374_ = lean_name_eq(v_x_3372_, v___x_3373_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___lam__0___boxed(lean_object* v_x_3375_){
_start:
{
uint8_t v_res_3376_; lean_object* v_r_3377_; 
v_res_3376_ = l_Lean_MessageData_isDeprecationWarning___lam__0(v_x_3375_);
lean_dec(v_x_3375_);
v_r_3377_ = lean_box(v_res_3376_);
return v_r_3377_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object* v_msg_3379_){
_start:
{
lean_object* v___f_3380_; uint8_t v___x_3381_; 
v___f_3380_ = ((lean_object*)(l_Lean_MessageData_isDeprecationWarning___closed__0));
v___x_3381_ = l_Lean_MessageData_hasTag(v___f_3380_, v_msg_3379_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___boxed(lean_object* v_msg_3382_){
_start:
{
uint8_t v_res_3383_; lean_object* v_r_3384_; 
v_res_3383_ = l_Lean_MessageData_isDeprecationWarning(v_msg_3382_);
v_r_3384_ = lean_box(v_res_3383_);
return v_r_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName(lean_object* v_env_3385_, lean_object* v_declName_3386_){
_start:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; 
v___x_3387_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3388_ = l_Lean_Linter_deprecatedAttr;
v___x_3389_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3385_, v_declName_3386_);
v___x_3390_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3387_, v___x_3388_, v_env_3385_, v_declName_3386_, v___x_3389_);
lean_dec(v___x_3389_);
if (lean_obj_tag(v___x_3390_) == 0)
{
lean_object* v___x_3391_; 
v___x_3391_ = lean_box(0);
return v___x_3391_;
}
else
{
lean_object* v_val_3392_; lean_object* v_newName_x3f_3393_; 
v_val_3392_ = lean_ctor_get(v___x_3390_, 0);
lean_inc(v_val_3392_);
lean_dec_ref_known(v___x_3390_, 1);
v_newName_x3f_3393_ = lean_ctor_get(v_val_3392_, 0);
lean_inc(v_newName_x3f_3393_);
lean_dec(v_val_3392_);
return v_newName_x3f_3393_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl(lean_object* v_x_3394_){
_start:
{
lean_object* v___x_3395_; 
v___x_3395_ = lean_obj_tag_nat(v_x_3394_);
return v___x_3395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl___boxed(lean_object* v_x_3396_){
_start:
{
lean_object* v_res_3397_; 
v_res_3397_ = l_Lean_Linter_DeprecationHint_ctorIdx___impl(v_x_3396_);
lean_dec(v_x_3396_);
return v_res_3397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___redArg(lean_object* v_t_3398_, lean_object* v_k_3399_){
_start:
{
if (lean_obj_tag(v_t_3398_) == 2)
{
lean_object* v_mk_3400_; lean_object* v___x_3401_; 
v_mk_3400_ = lean_ctor_get(v_t_3398_, 0);
lean_inc_ref(v_mk_3400_);
lean_dec_ref_known(v_t_3398_, 1);
v___x_3401_ = lean_apply_1(v_k_3399_, v_mk_3400_);
return v___x_3401_;
}
else
{
lean_dec(v_t_3398_);
return v_k_3399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim(lean_object* v_motive_3402_, lean_object* v_ctorIdx_3403_, lean_object* v_t_3404_, lean_object* v_h_3405_, lean_object* v_k_3406_){
_start:
{
lean_object* v___x_3407_; 
v___x_3407_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3404_, v_k_3406_);
return v___x_3407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___boxed(lean_object* v_motive_3408_, lean_object* v_ctorIdx_3409_, lean_object* v_t_3410_, lean_object* v_h_3411_, lean_object* v_k_3412_){
_start:
{
lean_object* v_res_3413_; 
v_res_3413_ = l_Lean_Linter_DeprecationHint_ctorElim(v_motive_3408_, v_ctorIdx_3409_, v_t_3410_, v_h_3411_, v_k_3412_);
lean_dec(v_ctorIdx_3409_);
return v_res_3413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim___redArg(lean_object* v_t_3414_, lean_object* v_none_3415_){
_start:
{
lean_object* v___x_3416_; 
v___x_3416_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3414_, v_none_3415_);
return v___x_3416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim(lean_object* v_motive_3417_, lean_object* v_t_3418_, lean_object* v_h_3419_, lean_object* v_none_3420_){
_start:
{
lean_object* v___x_3421_; 
v___x_3421_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3418_, v_none_3420_);
return v___x_3421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim___redArg(lean_object* v_t_3422_, lean_object* v_ident_3423_){
_start:
{
lean_object* v___x_3424_; 
v___x_3424_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3422_, v_ident_3423_);
return v___x_3424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim(lean_object* v_motive_3425_, lean_object* v_t_3426_, lean_object* v_h_3427_, lean_object* v_ident_3428_){
_start:
{
lean_object* v___x_3429_; 
v___x_3429_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3426_, v_ident_3428_);
return v___x_3429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim___redArg(lean_object* v_t_3430_, lean_object* v_custom_3431_){
_start:
{
lean_object* v___x_3432_; 
v___x_3432_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3430_, v_custom_3431_);
return v___x_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim(lean_object* v_motive_3433_, lean_object* v_t_3434_, lean_object* v_h_3435_, lean_object* v_custom_3436_){
_start:
{
lean_object* v___x_3437_; 
v___x_3437_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3434_, v_custom_3436_);
return v___x_3437_;
}
}
static lean_object* _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1(void){
_start:
{
lean_object* v___x_3439_; lean_object* v___x_3440_; 
v___x_3439_ = ((lean_object*)(l_Lean_Linter_mkReplacementHint___redArg___closed__0));
v___x_3440_ = l_Lean_stringToMessageData(v___x_3439_);
return v___x_3440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg(lean_object* v_ref_3441_, lean_object* v_replacement_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_){
_start:
{
uint8_t v___x_3446_; lean_object* v___x_3447_; 
v___x_3446_ = 1;
v___x_3447_ = l_Lean_Syntax_getRange_x3f(v_ref_3441_, v___x_3446_);
if (lean_obj_tag(v___x_3447_) == 0)
{
lean_object* v___x_3448_; lean_object* v___x_3449_; 
lean_dec_ref(v_replacement_3442_);
lean_dec(v_ref_3441_);
v___x_3448_ = l_Lean_MessageData_nil;
v___x_3449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3449_, 0, v___x_3448_);
return v___x_3449_;
}
else
{
lean_object* v___x_3451_; uint8_t v_isShared_3452_; uint8_t v_isSharedCheck_3467_; 
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3447_);
if (v_isSharedCheck_3467_ == 0)
{
lean_object* v_unused_3468_; 
v_unused_3468_ = lean_ctor_get(v___x_3447_, 0);
lean_dec(v_unused_3468_);
v___x_3451_ = v___x_3447_;
v_isShared_3452_ = v_isSharedCheck_3467_;
goto v_resetjp_3450_;
}
else
{
lean_dec(v___x_3447_);
v___x_3451_ = lean_box(0);
v_isShared_3452_ = v_isSharedCheck_3467_;
goto v_resetjp_3450_;
}
v_resetjp_3450_:
{
lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; uint8_t v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3463_; 
v___x_3453_ = lean_obj_once(&l_Lean_Linter_mkReplacementHint___redArg___closed__1, &l_Lean_Linter_mkReplacementHint___redArg___closed__1_once, _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1);
v___x_3454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3454_, 0, v_replacement_3442_);
v___x_3455_ = lean_box(0);
v___x_3456_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3456_, 0, v___x_3454_);
lean_ctor_set(v___x_3456_, 1, v___x_3455_);
lean_ctor_set(v___x_3456_, 2, v___x_3455_);
lean_ctor_set(v___x_3456_, 3, v___x_3455_);
lean_ctor_set(v___x_3456_, 4, v___x_3455_);
lean_ctor_set(v___x_3456_, 5, v___x_3455_);
v___x_3457_ = 0;
v___x_3458_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3458_, 0, v___x_3456_);
lean_ctor_set(v___x_3458_, 1, v___x_3455_);
lean_ctor_set(v___x_3458_, 2, v___x_3455_);
lean_ctor_set_uint8(v___x_3458_, sizeof(void*)*3, v___x_3457_);
v___x_3459_ = lean_unsigned_to_nat(1u);
v___x_3460_ = lean_mk_empty_array_with_capacity(v___x_3459_);
v___x_3461_ = lean_array_push(v___x_3460_, v___x_3458_);
if (v_isShared_3452_ == 0)
{
lean_ctor_set(v___x_3451_, 0, v_ref_3441_);
v___x_3463_ = v___x_3451_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_ref_3441_);
v___x_3463_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
uint8_t v___x_3464_; lean_object* v___x_3465_; 
v___x_3464_ = 0;
v___x_3465_ = l_Lean_MessageData_hint(v___x_3453_, v___x_3461_, v___x_3463_, v___x_3455_, v___x_3464_, v_a_3443_, v_a_3444_);
lean_dec_ref(v___x_3461_);
return v___x_3465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object* v_ref_3469_, lean_object* v_replacement_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_){
_start:
{
lean_object* v_res_3474_; 
v_res_3474_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3469_, v_replacement_3470_, v_a_3471_, v_a_3472_);
lean_dec(v_a_3472_);
lean_dec_ref(v_a_3471_);
return v_res_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint(lean_object* v_ref_3475_, lean_object* v_replacement_3476_, lean_object* v_a_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_){
_start:
{
lean_object* v___x_3482_; 
v___x_3482_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3475_, v_replacement_3476_, v_a_3479_, v_a_3480_);
return v___x_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object* v_ref_3483_, lean_object* v_replacement_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l_Lean_Linter_mkReplacementHint(v_ref_3483_, v_replacement_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_);
lean_dec(v_a_3488_);
lean_dec_ref(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec_ref(v_a_3485_);
return v_res_3490_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object* v_x_3491_, lean_object* v_x_3492_){
_start:
{
if (lean_obj_tag(v_x_3491_) == 0)
{
if (lean_obj_tag(v_x_3492_) == 0)
{
uint8_t v___x_3493_; 
v___x_3493_ = 1;
return v___x_3493_;
}
else
{
uint8_t v___x_3494_; 
v___x_3494_ = 0;
return v___x_3494_;
}
}
else
{
if (lean_obj_tag(v_x_3492_) == 0)
{
uint8_t v___x_3495_; 
v___x_3495_ = 0;
return v___x_3495_;
}
else
{
lean_object* v_head_3496_; lean_object* v_tail_3497_; lean_object* v_head_3498_; lean_object* v_tail_3499_; uint8_t v___x_3500_; 
v_head_3496_ = lean_ctor_get(v_x_3491_, 0);
v_tail_3497_ = lean_ctor_get(v_x_3491_, 1);
v_head_3498_ = lean_ctor_get(v_x_3492_, 0);
v_tail_3499_ = lean_ctor_get(v_x_3492_, 1);
v___x_3500_ = lean_string_dec_eq(v_head_3496_, v_head_3498_);
if (v___x_3500_ == 0)
{
return v___x_3500_;
}
else
{
v_x_3491_ = v_tail_3497_;
v_x_3492_ = v_tail_3499_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object* v_x_3502_, lean_object* v_x_3503_){
_start:
{
uint8_t v_res_3504_; lean_object* v_r_3505_; 
v_res_3504_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_x_3502_, v_x_3503_);
lean_dec(v_x_3503_);
lean_dec(v_x_3502_);
v_r_3505_ = lean_box(v_res_3504_);
return v_r_3505_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object* v_x_3506_, lean_object* v_x_3507_){
_start:
{
if (lean_obj_tag(v_x_3506_) == 0)
{
if (lean_obj_tag(v_x_3507_) == 0)
{
uint8_t v___x_3508_; 
v___x_3508_ = 1;
return v___x_3508_;
}
else
{
uint8_t v___x_3509_; 
v___x_3509_ = 0;
return v___x_3509_;
}
}
else
{
if (lean_obj_tag(v_x_3507_) == 0)
{
uint8_t v___x_3510_; 
v___x_3510_ = 0;
return v___x_3510_;
}
else
{
lean_object* v_head_3511_; lean_object* v_head_3512_; lean_object* v_tail_3513_; lean_object* v_tail_3514_; lean_object* v_fst_3515_; lean_object* v_snd_3516_; lean_object* v_fst_3517_; lean_object* v_snd_3518_; uint8_t v___x_3519_; 
v_head_3511_ = lean_ctor_get(v_x_3506_, 0);
v_head_3512_ = lean_ctor_get(v_x_3507_, 0);
v_tail_3513_ = lean_ctor_get(v_x_3506_, 1);
v_tail_3514_ = lean_ctor_get(v_x_3507_, 1);
v_fst_3515_ = lean_ctor_get(v_head_3511_, 0);
v_snd_3516_ = lean_ctor_get(v_head_3511_, 1);
v_fst_3517_ = lean_ctor_get(v_head_3512_, 0);
v_snd_3518_ = lean_ctor_get(v_head_3512_, 1);
v___x_3519_ = lean_name_eq(v_fst_3515_, v_fst_3517_);
if (v___x_3519_ == 0)
{
return v___x_3519_;
}
else
{
uint8_t v___x_3520_; 
v___x_3520_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_snd_3516_, v_snd_3518_);
if (v___x_3520_ == 0)
{
return v___x_3520_;
}
else
{
v_x_3506_ = v_tail_3513_;
v_x_3507_ = v_tail_3514_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object* v_x_3522_, lean_object* v_x_3523_){
_start:
{
uint8_t v_res_3524_; lean_object* v_r_3525_; 
v_res_3524_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_x_3522_, v_x_3523_);
lean_dec(v_x_3523_);
lean_dec(v_x_3522_);
v_r_3525_ = lean_box(v_res_3524_);
return v_r_3525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint(lean_object* v_declName_3526_, lean_object* v_newName_3527_, lean_object* v_a_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_){
_start:
{
lean_object* v_ref_3533_; 
v_ref_3533_ = lean_ctor_get(v_a_3530_, 2);
if (lean_obj_tag(v_ref_3533_) == 3)
{
lean_object* v_val_3534_; uint8_t v___x_3535_; 
v_val_3534_ = lean_ctor_get(v_ref_3533_, 2);
v___x_3535_ = l_Lean_Name_hasMacroScopes(v_val_3534_);
if (v___x_3535_ == 0)
{
uint8_t v___x_3536_; lean_object* v___x_3537_; 
v___x_3536_ = 1;
lean_inc(v_val_3534_);
v___x_3537_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29(v_val_3534_, v___x_3536_, v_a_3528_, v_a_3529_, v_a_3530_, v_a_3531_);
if (lean_obj_tag(v___x_3537_) == 0)
{
lean_object* v_a_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3571_; 
v_a_3538_ = lean_ctor_get(v___x_3537_, 0);
v_isSharedCheck_3571_ = !lean_is_exclusive(v___x_3537_);
if (v_isSharedCheck_3571_ == 0)
{
v___x_3540_ = v___x_3537_;
v_isShared_3541_ = v_isSharedCheck_3571_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_a_3538_);
lean_dec(v___x_3537_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3571_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; uint8_t v___x_3545_; 
v___x_3542_ = lean_box(0);
v___x_3543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3543_, 0, v_declName_3526_);
lean_ctor_set(v___x_3543_, 1, v___x_3542_);
v___x_3544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3543_);
lean_ctor_set(v___x_3544_, 1, v___x_3542_);
v___x_3545_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_a_3538_, v___x_3544_);
lean_dec_ref_known(v___x_3544_, 2);
lean_dec(v_a_3538_);
if (v___x_3545_ == 0)
{
lean_object* v___x_3546_; lean_object* v___x_3548_; 
lean_dec(v_newName_3527_);
v___x_3546_ = l_Lean_MessageData_nil;
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 0, v___x_3546_);
v___x_3548_ = v___x_3540_;
goto v_reusejp_3547_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v___x_3546_);
v___x_3548_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3547_;
}
v_reusejp_3547_:
{
return v___x_3548_;
}
}
else
{
lean_object* v___x_3550_; 
lean_del_object(v___x_3540_);
v___x_3550_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_newName_3527_, v___x_3535_, v_a_3528_, v_a_3529_, v_a_3530_, v_a_3531_);
if (lean_obj_tag(v___x_3550_) == 0)
{
lean_object* v_a_3551_; lean_object* v___x_3553_; uint8_t v_isShared_3554_; uint8_t v_isSharedCheck_3562_; 
v_a_3551_ = lean_ctor_get(v___x_3550_, 0);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___x_3550_);
if (v_isSharedCheck_3562_ == 0)
{
v___x_3553_ = v___x_3550_;
v_isShared_3554_ = v_isSharedCheck_3562_;
goto v_resetjp_3552_;
}
else
{
lean_inc(v_a_3551_);
lean_dec(v___x_3550_);
v___x_3553_ = lean_box(0);
v_isShared_3554_ = v_isSharedCheck_3562_;
goto v_resetjp_3552_;
}
v_resetjp_3552_:
{
if (lean_obj_tag(v_a_3551_) == 1)
{
lean_object* v_val_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; 
lean_del_object(v___x_3553_);
v_val_3555_ = lean_ctor_get(v_a_3551_, 0);
lean_inc(v_val_3555_);
lean_dec_ref_known(v_a_3551_, 1);
v___x_3556_ = l_Lean_Name_toString(v_val_3555_, v___x_3536_);
lean_inc_ref(v_ref_3533_);
v___x_3557_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3533_, v___x_3556_, v_a_3530_, v_a_3531_);
return v___x_3557_;
}
else
{
lean_object* v___x_3558_; lean_object* v___x_3560_; 
lean_dec(v_a_3551_);
v___x_3558_ = l_Lean_MessageData_nil;
if (v_isShared_3554_ == 0)
{
lean_ctor_set(v___x_3553_, 0, v___x_3558_);
v___x_3560_ = v___x_3553_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3561_; 
v_reuseFailAlloc_3561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3561_, 0, v___x_3558_);
v___x_3560_ = v_reuseFailAlloc_3561_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
return v___x_3560_;
}
}
}
}
else
{
lean_object* v_a_3563_; lean_object* v___x_3565_; uint8_t v_isShared_3566_; uint8_t v_isSharedCheck_3570_; 
v_a_3563_ = lean_ctor_get(v___x_3550_, 0);
v_isSharedCheck_3570_ = !lean_is_exclusive(v___x_3550_);
if (v_isSharedCheck_3570_ == 0)
{
v___x_3565_ = v___x_3550_;
v_isShared_3566_ = v_isSharedCheck_3570_;
goto v_resetjp_3564_;
}
else
{
lean_inc(v_a_3563_);
lean_dec(v___x_3550_);
v___x_3565_ = lean_box(0);
v_isShared_3566_ = v_isSharedCheck_3570_;
goto v_resetjp_3564_;
}
v_resetjp_3564_:
{
lean_object* v___x_3568_; 
if (v_isShared_3566_ == 0)
{
v___x_3568_ = v___x_3565_;
goto v_reusejp_3567_;
}
else
{
lean_object* v_reuseFailAlloc_3569_; 
v_reuseFailAlloc_3569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3569_, 0, v_a_3563_);
v___x_3568_ = v_reuseFailAlloc_3569_;
goto v_reusejp_3567_;
}
v_reusejp_3567_:
{
return v___x_3568_;
}
}
}
}
}
}
else
{
lean_object* v_a_3572_; lean_object* v___x_3574_; uint8_t v_isShared_3575_; uint8_t v_isSharedCheck_3579_; 
lean_dec(v_newName_3527_);
lean_dec(v_declName_3526_);
v_a_3572_ = lean_ctor_get(v___x_3537_, 0);
v_isSharedCheck_3579_ = !lean_is_exclusive(v___x_3537_);
if (v_isSharedCheck_3579_ == 0)
{
v___x_3574_ = v___x_3537_;
v_isShared_3575_ = v_isSharedCheck_3579_;
goto v_resetjp_3573_;
}
else
{
lean_inc(v_a_3572_);
lean_dec(v___x_3537_);
v___x_3574_ = lean_box(0);
v_isShared_3575_ = v_isSharedCheck_3579_;
goto v_resetjp_3573_;
}
v_resetjp_3573_:
{
lean_object* v___x_3577_; 
if (v_isShared_3575_ == 0)
{
v___x_3577_ = v___x_3574_;
goto v_reusejp_3576_;
}
else
{
lean_object* v_reuseFailAlloc_3578_; 
v_reuseFailAlloc_3578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3578_, 0, v_a_3572_);
v___x_3577_ = v_reuseFailAlloc_3578_;
goto v_reusejp_3576_;
}
v_reusejp_3576_:
{
return v___x_3577_;
}
}
}
}
else
{
lean_object* v___x_3580_; lean_object* v___x_3581_; 
lean_dec(v_newName_3527_);
lean_dec(v_declName_3526_);
v___x_3580_ = l_Lean_MessageData_nil;
v___x_3581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3581_, 0, v___x_3580_);
return v___x_3581_;
}
}
else
{
lean_object* v___x_3582_; lean_object* v___x_3583_; 
lean_dec(v_newName_3527_);
lean_dec(v_declName_3526_);
v___x_3582_ = l_Lean_MessageData_nil;
v___x_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3582_);
return v___x_3583_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object* v_declName_3584_, lean_object* v_newName_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_){
_start:
{
lean_object* v_res_3591_; 
v_res_3591_ = l_Lean_Linter_mkIdentHint(v_declName_3584_, v_newName_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_);
lean_dec(v_a_3589_);
lean_dec_ref(v_a_3588_);
lean_dec(v_a_3587_);
lean_dec_ref(v_a_3586_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object* v_a_3592_, lean_object* v_b_3593_){
_start:
{
lean_object* v_countdown_3594_; lean_object* v_inner_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3618_; 
v_countdown_3594_ = lean_ctor_get(v_a_3592_, 0);
v_inner_3595_ = lean_ctor_get(v_a_3592_, 1);
v_isSharedCheck_3618_ = !lean_is_exclusive(v_a_3592_);
if (v_isSharedCheck_3618_ == 0)
{
v___x_3597_ = v_a_3592_;
v_isShared_3598_ = v_isSharedCheck_3618_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_inner_3595_);
lean_inc(v_countdown_3594_);
lean_dec(v_a_3592_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3618_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3599_; lean_object* v_it_3601_; lean_object* v_out_3602_; uint8_t v___x_3609_; 
v___x_3599_ = lean_unsigned_to_nat(1u);
v___x_3609_ = lean_nat_dec_eq(v_countdown_3594_, v___x_3599_);
if (v___x_3609_ == 0)
{
switch(lean_obj_tag(v_inner_3595_))
{
case 0:
{
lean_del_object(v___x_3597_);
lean_dec(v_countdown_3594_);
return v_b_3593_;
}
case 1:
{
lean_object* v_pre_3610_; lean_object* v_str_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; 
v_pre_3610_ = lean_ctor_get(v_inner_3595_, 0);
lean_inc(v_pre_3610_);
v_str_3611_ = lean_ctor_get(v_inner_3595_, 1);
lean_inc_ref(v_str_3611_);
lean_dec_ref_known(v_inner_3595_, 2);
v___x_3612_ = lean_box(0);
v___x_3613_ = l_Lean_Name_str___override(v___x_3612_, v_str_3611_);
v_it_3601_ = v_pre_3610_;
v_out_3602_ = v___x_3613_;
goto v___jp_3600_;
}
default: 
{
lean_object* v_pre_3614_; lean_object* v_i_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v_pre_3614_ = lean_ctor_get(v_inner_3595_, 0);
lean_inc(v_pre_3614_);
v_i_3615_ = lean_ctor_get(v_inner_3595_, 1);
lean_inc(v_i_3615_);
lean_dec_ref_known(v_inner_3595_, 2);
v___x_3616_ = lean_box(0);
v___x_3617_ = l_Lean_Name_num___override(v___x_3616_, v_i_3615_);
v_it_3601_ = v_pre_3614_;
v_out_3602_ = v___x_3617_;
goto v___jp_3600_;
}
}
}
else
{
lean_del_object(v___x_3597_);
lean_dec(v_inner_3595_);
lean_dec(v_countdown_3594_);
return v_b_3593_;
}
v___jp_3600_:
{
lean_object* v___x_3603_; lean_object* v___x_3605_; 
v___x_3603_ = lean_nat_sub(v_countdown_3594_, v___x_3599_);
lean_dec(v_countdown_3594_);
if (v_isShared_3598_ == 0)
{
lean_ctor_set(v___x_3597_, 1, v_it_3601_);
lean_ctor_set(v___x_3597_, 0, v___x_3603_);
v___x_3605_ = v___x_3597_;
goto v_reusejp_3604_;
}
else
{
lean_object* v_reuseFailAlloc_3608_; 
v_reuseFailAlloc_3608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3608_, 0, v___x_3603_);
lean_ctor_set(v_reuseFailAlloc_3608_, 1, v_it_3601_);
v___x_3605_ = v_reuseFailAlloc_3608_;
goto v_reusejp_3604_;
}
v_reusejp_3604_:
{
lean_object* v___x_3606_; 
v___x_3606_ = lean_array_push(v_b_3593_, v_out_3602_);
v_a_3592_ = v___x_3605_;
v_b_3593_ = v___x_3606_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object* v_o_3619_, lean_object* v___y_3620_){
_start:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v_env_3624_; lean_object* v___x_3625_; lean_object* v_toEnvExtension_3626_; lean_object* v_asyncMode_3627_; lean_object* v___x_3628_; uint8_t v___x_3629_; lean_object* v___x_3630_; lean_object* v_merged_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3639_; 
v___x_3622_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_3623_ = lean_st_ref_get(v___y_3620_);
v_env_3624_ = lean_ctor_get(v___x_3623_, 0);
lean_inc_ref(v_env_3624_);
lean_dec(v___x_3623_);
v___x_3625_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_3626_ = lean_ctor_get(v___x_3625_, 0);
v_asyncMode_3627_ = lean_ctor_get(v_toEnvExtension_3626_, 2);
v___x_3628_ = lean_box(0);
v___x_3629_ = 0;
v___x_3630_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3622_, v___x_3625_, v_env_3624_, v_asyncMode_3627_, v___x_3628_, v___x_3629_);
v_merged_3631_ = lean_ctor_get(v___x_3630_, 0);
v_isSharedCheck_3639_ = !lean_is_exclusive(v___x_3630_);
if (v_isSharedCheck_3639_ == 0)
{
lean_object* v_unused_3640_; 
v_unused_3640_ = lean_ctor_get(v___x_3630_, 1);
lean_dec(v_unused_3640_);
v___x_3633_ = v___x_3630_;
v_isShared_3634_ = v_isSharedCheck_3639_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_merged_3631_);
lean_dec(v___x_3630_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3639_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3636_; 
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 1, v_merged_3631_);
lean_ctor_set(v___x_3633_, 0, v_o_3619_);
v___x_3636_ = v___x_3633_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v_o_3619_);
lean_ctor_set(v_reuseFailAlloc_3638_, 1, v_merged_3631_);
v___x_3636_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
lean_object* v___x_3637_; 
v___x_3637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3637_, 0, v___x_3636_);
return v___x_3637_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object* v_o_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v_res_3644_; 
v_res_3644_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3641_, v___y_3642_);
lean_dec(v___y_3642_);
return v_res_3644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_){
_start:
{
lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3650_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3647_);
v___x_3651_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v___x_3650_, v___y_3648_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0___boxed(lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
return v_res_3657_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__1(void){
_start:
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3659_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__0));
v___x_3660_ = l_Lean_stringToMessageData(v___x_3659_);
return v___x_3660_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__3(void){
_start:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3662_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__2));
v___x_3663_ = l_Lean_stringToMessageData(v___x_3662_);
return v___x_3663_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__5(void){
_start:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; 
v___x_3665_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__4));
v___x_3666_ = l_Lean_stringToMessageData(v___x_3665_);
return v___x_3666_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__7(void){
_start:
{
lean_object* v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__6));
v___x_3669_ = l_Lean_stringToMessageData(v___x_3668_);
return v___x_3669_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__9(void){
_start:
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__8));
v___x_3672_ = l_Lean_stringToMessageData(v___x_3671_);
return v___x_3672_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__11(void){
_start:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3675_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__10));
v___x_3676_ = l_Lean_MessageData_ofFormat(v___x_3675_);
return v___x_3676_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__13(void){
_start:
{
lean_object* v___x_3678_; lean_object* v___x_3679_; 
v___x_3678_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__12));
v___x_3679_ = l_Lean_stringToMessageData(v___x_3678_);
return v___x_3679_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__15(void){
_start:
{
lean_object* v___x_3681_; lean_object* v___x_3682_; 
v___x_3681_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__14));
v___x_3682_ = l_Lean_stringToMessageData(v___x_3681_);
return v___x_3682_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__17(void){
_start:
{
lean_object* v___x_3684_; lean_object* v___x_3685_; 
v___x_3684_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__16));
v___x_3685_ = l_Lean_stringToMessageData(v___x_3684_);
return v___x_3685_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__19(void){
_start:
{
lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3687_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__18));
v___x_3688_ = l_Lean_stringToMessageData(v___x_3687_);
return v___x_3688_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__21(void){
_start:
{
lean_object* v___x_3690_; lean_object* v___x_3691_; 
v___x_3690_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__20));
v___x_3691_ = l_Lean_stringToMessageData(v___x_3690_);
return v___x_3691_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__23(void){
_start:
{
lean_object* v___x_3693_; lean_object* v___x_3694_; 
v___x_3693_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__22));
v___x_3694_ = l_Lean_stringToMessageData(v___x_3693_);
return v___x_3694_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__25(void){
_start:
{
lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3696_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__24));
v___x_3697_ = l_Lean_stringToMessageData(v___x_3696_);
return v___x_3697_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__27(void){
_start:
{
lean_object* v___x_3699_; lean_object* v___x_3700_; 
v___x_3699_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__26));
v___x_3700_ = l_Lean_stringToMessageData(v___x_3699_);
return v___x_3700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated(lean_object* v_declName_3701_, lean_object* v_hint_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_){
_start:
{
lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v_a_3710_; lean_object* v___x_3712_; uint8_t v_isShared_3713_; uint8_t v_isSharedCheck_3908_; 
v___x_3708_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3709_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_);
v_a_3710_ = lean_ctor_get(v___x_3709_, 0);
v_isSharedCheck_3908_ = !lean_is_exclusive(v___x_3709_);
if (v_isSharedCheck_3908_ == 0)
{
v___x_3712_ = v___x_3709_;
v_isShared_3713_ = v_isSharedCheck_3908_;
goto v_resetjp_3711_;
}
else
{
lean_inc(v_a_3710_);
lean_dec(v___x_3709_);
v___x_3712_ = lean_box(0);
v_isShared_3713_ = v_isSharedCheck_3908_;
goto v_resetjp_3711_;
}
v_resetjp_3711_:
{
lean_object* v___x_3714_; uint8_t v___x_3715_; lean_object* v_extraMsg_3717_; lean_object* v___y_3718_; lean_object* v___y_3719_; lean_object* v___y_3720_; lean_object* v___y_3721_; 
v___x_3714_ = l_Lean_Linter_linter_deprecated;
v___x_3715_ = l_Lean_Linter_getLinterValue(v___x_3714_, v_a_3710_);
lean_dec(v_a_3710_);
if (v___x_3715_ == 0)
{
lean_object* v___x_3731_; lean_object* v___x_3733_; 
lean_dec(v_hint_3702_);
lean_dec(v_declName_3701_);
v___x_3731_ = lean_box(0);
if (v_isShared_3713_ == 0)
{
lean_ctor_set(v___x_3712_, 0, v___x_3731_);
v___x_3733_ = v___x_3712_;
goto v_reusejp_3732_;
}
else
{
lean_object* v_reuseFailAlloc_3734_; 
v_reuseFailAlloc_3734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3734_, 0, v___x_3731_);
v___x_3733_ = v_reuseFailAlloc_3734_;
goto v_reusejp_3732_;
}
v_reusejp_3732_:
{
return v___x_3733_;
}
}
else
{
lean_object* v___x_3735_; lean_object* v_env_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; 
v___x_3735_ = lean_st_ref_get(v_a_3706_);
v_env_3736_ = lean_ctor_get(v___x_3735_, 0);
lean_inc_ref(v_env_3736_);
lean_dec(v___x_3735_);
v___x_3737_ = l_Lean_Linter_deprecatedAttr;
v___x_3738_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3736_, v_declName_3701_);
lean_inc(v_declName_3701_);
v___x_3739_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3708_, v___x_3737_, v_env_3736_, v_declName_3701_, v___x_3738_);
lean_dec(v___x_3738_);
if (lean_obj_tag(v___x_3739_) == 1)
{
lean_object* v_val_3740_; lean_object* v_text_x3f_3741_; 
lean_del_object(v___x_3712_);
v_val_3740_ = lean_ctor_get(v___x_3739_, 0);
lean_inc(v_val_3740_);
lean_dec_ref_known(v___x_3739_, 1);
v_text_x3f_3741_ = lean_ctor_get(v_val_3740_, 1);
if (lean_obj_tag(v_text_x3f_3741_) == 0)
{
lean_object* v_newName_x3f_3742_; 
v_newName_x3f_3742_ = lean_ctor_get(v_val_3740_, 0);
lean_inc(v_newName_x3f_3742_);
lean_dec(v_val_3740_);
if (lean_obj_tag(v_newName_x3f_3742_) == 0)
{
lean_object* v___x_3743_; 
lean_dec(v_hint_3702_);
v___x_3743_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v_extraMsg_3717_ = v___x_3743_;
v___y_3718_ = v_a_3703_;
v___y_3719_ = v_a_3704_;
v___y_3720_ = v_a_3705_;
v___y_3721_ = v_a_3706_;
goto v___jp_3716_;
}
else
{
lean_object* v_val_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v_env_3751_; lean_object* v___x_3752_; uint8_t v___x_3753_; lean_object* v___x_3754_; 
v_val_3744_ = lean_ctor_get(v_newName_x3f_3742_, 0);
lean_inc_n(v_val_3744_, 2);
lean_dec_ref_known(v_newName_x3f_3742_, 1);
v___x_3745_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__3, &l_Lean_Linter_checkDeprecated___closed__3_once, _init_l_Lean_Linter_checkDeprecated___closed__3);
v___x_3746_ = l_Lean_MessageData_ofConstName(v_val_3744_, v___x_3715_);
lean_inc_ref(v___x_3746_);
v___x_3747_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3747_, 0, v___x_3745_);
lean_ctor_set(v___x_3747_, 1, v___x_3746_);
v___x_3748_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3749_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3749_, 0, v___x_3747_);
lean_ctor_set(v___x_3749_, 1, v___x_3748_);
v___x_3750_ = lean_st_ref_get(v_a_3706_);
v_env_3751_ = lean_ctor_get(v___x_3750_, 0);
lean_inc_ref_n(v_env_3751_, 2);
lean_dec(v___x_3750_);
v___x_3752_ = l_Lean_Name_getPrefix(v_declName_3701_);
v___x_3753_ = 0;
lean_inc(v_declName_3701_);
v___x_3754_ = l_Lean_Environment_findConstVal_x3f(v_env_3751_, v_declName_3701_, v___x_3753_);
if (lean_obj_tag(v___x_3754_) == 1)
{
lean_object* v_val_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; 
v_val_3755_ = lean_ctor_get(v___x_3754_, 0);
lean_inc(v_val_3755_);
lean_dec_ref_known(v___x_3754_, 1);
v___x_3756_ = l_Lean_Name_getPrefix(v_val_3744_);
lean_inc(v_val_3744_);
lean_inc_ref(v_env_3751_);
v___x_3757_ = l_Lean_Environment_findConstVal_x3f(v_env_3751_, v_val_3744_, v___x_3753_);
if (lean_obj_tag(v___x_3757_) == 1)
{
lean_object* v_val_3758_; lean_object* v___x_3759_; 
v_val_3758_ = lean_ctor_get(v___x_3757_, 0);
lean_inc(v_val_3758_);
lean_dec_ref_known(v___x_3757_, 1);
v___x_3759_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_3755_, v_val_3758_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_);
if (lean_obj_tag(v___x_3759_) == 0)
{
lean_object* v_a_3760_; lean_object* v_msg_3762_; lean_object* v___y_3763_; lean_object* v___y_3764_; lean_object* v___y_3765_; lean_object* v___y_3766_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3812_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v_msg_3832_; lean_object* v___y_3833_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v___y_3836_; uint8_t v___x_3880_; 
v_a_3760_ = lean_ctor_get(v___x_3759_, 0);
lean_inc(v_a_3760_);
lean_dec_ref_known(v___x_3759_, 1);
v___x_3880_ = lean_unbox(v_a_3760_);
if (v___x_3880_ == 0)
{
lean_object* v_type_3881_; lean_object* v_type_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
v_type_3881_ = lean_ctor_get(v_val_3758_, 2);
lean_inc_ref(v_type_3881_);
lean_dec(v_val_3758_);
v_type_3882_ = lean_ctor_get(v_val_3755_, 2);
lean_inc_ref(v_type_3882_);
lean_dec(v_val_3755_);
v___x_3883_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3884_ = l_Lean_indentExpr(v_type_3881_);
v___x_3885_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3885_, 0, v___x_3883_);
lean_ctor_set(v___x_3885_, 1, v___x_3884_);
v___x_3886_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3887_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3887_, 0, v___x_3885_);
lean_ctor_set(v___x_3887_, 1, v___x_3886_);
v___x_3888_ = l_Lean_indentExpr(v_type_3882_);
v___x_3889_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3887_);
lean_ctor_set(v___x_3889_, 1, v___x_3888_);
v___x_3890_ = l_Lean_MessageData_note(v___x_3889_);
v___x_3891_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3749_);
lean_ctor_set(v___x_3891_, 1, v___x_3890_);
v_msg_3832_ = v___x_3891_;
v___y_3833_ = v_a_3703_;
v___y_3834_ = v_a_3704_;
v___y_3835_ = v_a_3705_;
v___y_3836_ = v_a_3706_;
goto v___jp_3831_;
}
else
{
lean_dec(v_val_3758_);
lean_dec(v_val_3755_);
v_msg_3832_ = v___x_3749_;
v___y_3833_ = v_a_3703_;
v___y_3834_ = v_a_3704_;
v___y_3835_ = v_a_3705_;
v___y_3836_ = v_a_3706_;
goto v___jp_3831_;
}
v___jp_3761_:
{
uint8_t v___x_3767_; 
v___x_3767_ = lean_unbox(v_a_3760_);
lean_dec(v_a_3760_);
if (v___x_3767_ == 0)
{
lean_dec(v_val_3744_);
lean_dec(v_hint_3702_);
v_extraMsg_3717_ = v_msg_3762_;
v___y_3718_ = v___y_3763_;
v___y_3719_ = v___y_3764_;
v___y_3720_ = v___y_3765_;
v___y_3721_ = v___y_3766_;
goto v___jp_3716_;
}
else
{
switch(lean_obj_tag(v_hint_3702_))
{
case 0:
{
lean_dec(v_val_3744_);
v_extraMsg_3717_ = v_msg_3762_;
v___y_3718_ = v___y_3763_;
v___y_3719_ = v___y_3764_;
v___y_3720_ = v___y_3765_;
v___y_3721_ = v___y_3766_;
goto v___jp_3716_;
}
case 1:
{
lean_object* v___x_3768_; 
lean_inc(v_declName_3701_);
v___x_3768_ = l_Lean_Linter_mkIdentHint(v_declName_3701_, v_val_3744_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_);
if (lean_obj_tag(v___x_3768_) == 0)
{
lean_object* v_a_3769_; lean_object* v___x_3770_; 
v_a_3769_ = lean_ctor_get(v___x_3768_, 0);
lean_inc(v_a_3769_);
lean_dec_ref_known(v___x_3768_, 1);
v___x_3770_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3770_, 0, v_msg_3762_);
lean_ctor_set(v___x_3770_, 1, v_a_3769_);
v_extraMsg_3717_ = v___x_3770_;
v___y_3718_ = v___y_3763_;
v___y_3719_ = v___y_3764_;
v___y_3720_ = v___y_3765_;
v___y_3721_ = v___y_3766_;
goto v___jp_3716_;
}
else
{
lean_object* v_a_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3778_; 
lean_dec_ref(v_msg_3762_);
lean_dec(v_declName_3701_);
v_a_3771_ = lean_ctor_get(v___x_3768_, 0);
v_isSharedCheck_3778_ = !lean_is_exclusive(v___x_3768_);
if (v_isSharedCheck_3778_ == 0)
{
v___x_3773_ = v___x_3768_;
v_isShared_3774_ = v_isSharedCheck_3778_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_a_3771_);
lean_dec(v___x_3768_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3778_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v___x_3776_; 
if (v_isShared_3774_ == 0)
{
v___x_3776_ = v___x_3773_;
goto v_reusejp_3775_;
}
else
{
lean_object* v_reuseFailAlloc_3777_; 
v_reuseFailAlloc_3777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3777_, 0, v_a_3771_);
v___x_3776_ = v_reuseFailAlloc_3777_;
goto v_reusejp_3775_;
}
v_reusejp_3775_:
{
return v___x_3776_;
}
}
}
}
default: 
{
lean_object* v_mk_3779_; lean_object* v___x_3780_; 
v_mk_3779_ = lean_ctor_get(v_hint_3702_, 0);
lean_inc_ref(v_mk_3779_);
lean_dec_ref_known(v_hint_3702_, 1);
lean_inc(v___y_3766_);
lean_inc_ref(v___y_3765_);
lean_inc(v___y_3764_);
lean_inc_ref(v___y_3763_);
v___x_3780_ = lean_apply_6(v_mk_3779_, v_val_3744_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_, lean_box(0));
if (lean_obj_tag(v___x_3780_) == 0)
{
lean_object* v_a_3781_; lean_object* v___x_3782_; 
v_a_3781_ = lean_ctor_get(v___x_3780_, 0);
lean_inc(v_a_3781_);
lean_dec_ref_known(v___x_3780_, 1);
v___x_3782_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3782_, 0, v_msg_3762_);
lean_ctor_set(v___x_3782_, 1, v_a_3781_);
v_extraMsg_3717_ = v___x_3782_;
v___y_3718_ = v___y_3763_;
v___y_3719_ = v___y_3764_;
v___y_3720_ = v___y_3765_;
v___y_3721_ = v___y_3766_;
goto v___jp_3716_;
}
else
{
lean_object* v_a_3783_; lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3790_; 
lean_dec_ref(v_msg_3762_);
lean_dec(v_declName_3701_);
v_a_3783_ = lean_ctor_get(v___x_3780_, 0);
v_isSharedCheck_3790_ = !lean_is_exclusive(v___x_3780_);
if (v_isSharedCheck_3790_ == 0)
{
v___x_3785_ = v___x_3780_;
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
else
{
lean_inc(v_a_3783_);
lean_dec(v___x_3780_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
lean_object* v___x_3788_; 
if (v_isShared_3786_ == 0)
{
v___x_3788_ = v___x_3785_;
goto v_reusejp_3787_;
}
else
{
lean_object* v_reuseFailAlloc_3789_; 
v_reuseFailAlloc_3789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3789_, 0, v_a_3783_);
v___x_3788_ = v_reuseFailAlloc_3789_;
goto v_reusejp_3787_;
}
v_reusejp_3787_:
{
return v___x_3788_;
}
}
}
}
}
}
}
v___jp_3791_:
{
lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; 
v___x_3798_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3799_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3799_, 0, v___x_3798_);
lean_ctor_set(v___x_3799_, 1, v___x_3746_);
v___x_3800_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__5, &l_Lean_Linter_checkDeprecated___closed__5_once, _init_l_Lean_Linter_checkDeprecated___closed__5);
v___x_3801_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3801_, 0, v___x_3799_);
lean_ctor_set(v___x_3801_, 1, v___x_3800_);
v___x_3802_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3802_, 0, v___x_3801_);
lean_ctor_set(v___x_3802_, 1, v___y_3797_);
v___x_3803_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__7, &l_Lean_Linter_checkDeprecated___closed__7_once, _init_l_Lean_Linter_checkDeprecated___closed__7);
v___x_3804_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3804_, 0, v___x_3802_);
lean_ctor_set(v___x_3804_, 1, v___x_3803_);
v___x_3805_ = l_Lean_MessageData_ofName(v___x_3756_);
v___x_3806_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3806_, 0, v___x_3804_);
lean_ctor_set(v___x_3806_, 1, v___x_3805_);
v___x_3807_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__9, &l_Lean_Linter_checkDeprecated___closed__9_once, _init_l_Lean_Linter_checkDeprecated___closed__9);
v___x_3808_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3808_, 0, v___x_3806_);
lean_ctor_set(v___x_3808_, 1, v___x_3807_);
v___x_3809_ = l_Lean_MessageData_note(v___x_3808_);
v___x_3810_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3810_, 0, v___y_3792_);
lean_ctor_set(v___x_3810_, 1, v___x_3809_);
v_msg_3762_ = v___x_3810_;
v___y_3763_ = v___y_3795_;
v___y_3764_ = v___y_3794_;
v___y_3765_ = v___y_3796_;
v___y_3766_ = v___y_3793_;
goto v___jp_3761_;
}
v___jp_3811_:
{
lean_object* v___x_3817_; 
v___x_3817_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__11, &l_Lean_Linter_checkDeprecated___closed__11_once, _init_l_Lean_Linter_checkDeprecated___closed__11);
v___y_3792_ = v___y_3812_;
v___y_3793_ = v___y_3813_;
v___y_3794_ = v___y_3815_;
v___y_3795_ = v___y_3814_;
v___y_3796_ = v___y_3816_;
v___y_3797_ = v___x_3817_;
goto v___jp_3791_;
}
v___jp_3818_:
{
lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; 
v___x_3825_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__13, &l_Lean_Linter_checkDeprecated___closed__13_once, _init_l_Lean_Linter_checkDeprecated___closed__13);
v___x_3826_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3826_, 0, v___x_3825_);
lean_ctor_set(v___x_3826_, 1, v___y_3824_);
v___x_3827_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__15, &l_Lean_Linter_checkDeprecated___closed__15_once, _init_l_Lean_Linter_checkDeprecated___closed__15);
v___x_3828_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3828_, 0, v___x_3826_);
lean_ctor_set(v___x_3828_, 1, v___x_3827_);
v___x_3829_ = l_Lean_MessageData_note(v___x_3828_);
v___x_3830_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3830_, 0, v___y_3819_);
lean_ctor_set(v___x_3830_, 1, v___x_3829_);
v_msg_3762_ = v___x_3830_;
v___y_3763_ = v___y_3822_;
v___y_3764_ = v___y_3821_;
v___y_3765_ = v___y_3823_;
v___y_3766_ = v___y_3820_;
goto v___jp_3761_;
}
v___jp_3831_:
{
uint8_t v___x_3837_; 
v___x_3837_ = l_Lean_Name_isAnonymous(v___x_3752_);
if (v___x_3837_ == 0)
{
uint8_t v___x_3838_; 
v___x_3838_ = lean_name_eq(v___x_3752_, v___x_3756_);
lean_dec(v___x_3752_);
if (v___x_3838_ == 0)
{
lean_dec(v___x_3756_);
lean_dec_ref(v_env_3751_);
lean_dec_ref(v___x_3746_);
if (lean_obj_tag(v_declName_3701_) == 1)
{
lean_object* v_str_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; 
v_str_3839_ = lean_ctor_get(v_declName_3701_, 1);
v___x_3840_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__17, &l_Lean_Linter_checkDeprecated___closed__17_once, _init_l_Lean_Linter_checkDeprecated___closed__17);
lean_inc_ref(v_str_3839_);
v___x_3841_ = l_Lean_stringToMessageData(v_str_3839_);
v___x_3842_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3842_, 0, v___x_3840_);
lean_ctor_set(v___x_3842_, 1, v___x_3841_);
v___x_3843_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__19, &l_Lean_Linter_checkDeprecated___closed__19_once, _init_l_Lean_Linter_checkDeprecated___closed__19);
v___x_3844_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3844_, 0, v___x_3842_);
lean_ctor_set(v___x_3844_, 1, v___x_3843_);
lean_inc(v_val_3744_);
v___x_3845_ = l_Lean_MessageData_ofConstName(v_val_3744_, v___x_3837_);
v___x_3846_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3846_, 0, v___x_3844_);
lean_ctor_set(v___x_3846_, 1, v___x_3845_);
v___x_3847_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__21, &l_Lean_Linter_checkDeprecated___closed__21_once, _init_l_Lean_Linter_checkDeprecated___closed__21);
v___x_3848_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3848_, 0, v___x_3846_);
lean_ctor_set(v___x_3848_, 1, v___x_3847_);
v___y_3819_ = v_msg_3832_;
v___y_3820_ = v___y_3836_;
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___y_3833_;
v___y_3823_ = v___y_3835_;
v___y_3824_ = v___x_3848_;
goto v___jp_3818_;
}
else
{
lean_object* v___x_3849_; 
v___x_3849_ = l_Lean_MessageData_nil;
v___y_3819_ = v_msg_3832_;
v___y_3820_ = v___y_3836_;
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___y_3833_;
v___y_3823_ = v___y_3835_;
v___y_3824_ = v___x_3849_;
goto v___jp_3818_;
}
}
else
{
uint8_t v___x_3850_; 
lean_inc(v_declName_3701_);
lean_inc_ref(v_env_3751_);
v___x_3850_ = l_Lean_isProtected(v_env_3751_, v_declName_3701_);
if (v___x_3850_ == 0)
{
uint8_t v___x_3851_; 
lean_inc(v_val_3744_);
v___x_3851_ = l_Lean_isProtected(v_env_3751_, v_val_3744_);
if (v___x_3851_ == 0)
{
lean_dec(v___x_3756_);
lean_dec_ref(v___x_3746_);
v_msg_3762_ = v_msg_3832_;
v___y_3763_ = v___y_3833_;
v___y_3764_ = v___y_3834_;
v___y_3765_ = v___y_3835_;
v___y_3766_ = v___y_3836_;
goto v___jp_3761_;
}
else
{
lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
v___x_3852_ = l_Lean_Name_revIter(v___x_3756_);
v___x_3853_ = lean_unsigned_to_nat(3u);
v___x_3854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3853_);
lean_ctor_set(v___x_3854_, 1, v___x_3852_);
v___x_3855_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_3856_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v___x_3854_, v___x_3855_);
v___x_3857_ = lean_array_to_list(v___x_3856_);
if (lean_obj_tag(v___x_3857_) == 1)
{
lean_object* v_tail_3858_; 
v_tail_3858_ = lean_ctor_get(v___x_3857_, 1);
lean_inc(v_tail_3858_);
if (lean_obj_tag(v_tail_3858_) == 1)
{
lean_object* v_tail_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3878_; 
v_tail_3859_ = lean_ctor_get(v_tail_3858_, 1);
v_isSharedCheck_3878_ = !lean_is_exclusive(v_tail_3858_);
if (v_isSharedCheck_3878_ == 0)
{
lean_object* v_unused_3879_; 
v_unused_3879_ = lean_ctor_get(v_tail_3858_, 0);
lean_dec(v_unused_3879_);
v___x_3861_ = v_tail_3858_;
v_isShared_3862_ = v_isSharedCheck_3878_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_tail_3859_);
lean_dec(v_tail_3858_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3878_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
if (lean_obj_tag(v_tail_3859_) == 0)
{
lean_object* v_head_3863_; lean_object* v___x_3865_; uint8_t v_isShared_3866_; uint8_t v_isSharedCheck_3876_; 
v_head_3863_ = lean_ctor_get(v___x_3857_, 0);
v_isSharedCheck_3876_ = !lean_is_exclusive(v___x_3857_);
if (v_isSharedCheck_3876_ == 0)
{
lean_object* v_unused_3877_; 
v_unused_3877_ = lean_ctor_get(v___x_3857_, 1);
lean_dec(v_unused_3877_);
v___x_3865_ = v___x_3857_;
v_isShared_3866_ = v_isSharedCheck_3876_;
goto v_resetjp_3864_;
}
else
{
lean_inc(v_head_3863_);
lean_dec(v___x_3857_);
v___x_3865_ = lean_box(0);
v_isShared_3866_ = v_isSharedCheck_3876_;
goto v_resetjp_3864_;
}
v_resetjp_3864_:
{
lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3870_; 
v___x_3867_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__23, &l_Lean_Linter_checkDeprecated___closed__23_once, _init_l_Lean_Linter_checkDeprecated___closed__23);
v___x_3868_ = l_Lean_MessageData_ofName(v_head_3863_);
if (v_isShared_3862_ == 0)
{
lean_ctor_set_tag(v___x_3861_, 7);
lean_ctor_set(v___x_3861_, 1, v___x_3868_);
lean_ctor_set(v___x_3861_, 0, v___x_3867_);
v___x_3870_ = v___x_3861_;
goto v_reusejp_3869_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3875_, 0, v___x_3867_);
lean_ctor_set(v_reuseFailAlloc_3875_, 1, v___x_3868_);
v___x_3870_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3869_;
}
v_reusejp_3869_:
{
lean_object* v___x_3871_; lean_object* v___x_3873_; 
v___x_3871_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__25, &l_Lean_Linter_checkDeprecated___closed__25_once, _init_l_Lean_Linter_checkDeprecated___closed__25);
if (v_isShared_3866_ == 0)
{
lean_ctor_set_tag(v___x_3865_, 7);
lean_ctor_set(v___x_3865_, 1, v___x_3871_);
lean_ctor_set(v___x_3865_, 0, v___x_3870_);
v___x_3873_ = v___x_3865_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v___x_3870_);
lean_ctor_set(v_reuseFailAlloc_3874_, 1, v___x_3871_);
v___x_3873_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
v___y_3792_ = v_msg_3832_;
v___y_3793_ = v___y_3836_;
v___y_3794_ = v___y_3834_;
v___y_3795_ = v___y_3833_;
v___y_3796_ = v___y_3835_;
v___y_3797_ = v___x_3873_;
goto v___jp_3791_;
}
}
}
}
else
{
lean_del_object(v___x_3861_);
lean_dec(v_tail_3859_);
lean_dec_ref_known(v___x_3857_, 2);
v___y_3812_ = v_msg_3832_;
v___y_3813_ = v___y_3836_;
v___y_3814_ = v___y_3833_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3811_;
}
}
}
else
{
lean_dec(v_tail_3858_);
lean_dec_ref_known(v___x_3857_, 2);
v___y_3812_ = v_msg_3832_;
v___y_3813_ = v___y_3836_;
v___y_3814_ = v___y_3833_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3811_;
}
}
else
{
lean_dec(v___x_3857_);
v___y_3812_ = v_msg_3832_;
v___y_3813_ = v___y_3836_;
v___y_3814_ = v___y_3833_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3811_;
}
}
}
else
{
lean_dec(v___x_3756_);
lean_dec_ref(v_env_3751_);
lean_dec_ref(v___x_3746_);
v_msg_3762_ = v_msg_3832_;
v___y_3763_ = v___y_3833_;
v___y_3764_ = v___y_3834_;
v___y_3765_ = v___y_3835_;
v___y_3766_ = v___y_3836_;
goto v___jp_3761_;
}
}
}
else
{
lean_dec(v___x_3756_);
lean_dec(v___x_3752_);
lean_dec_ref(v_env_3751_);
lean_dec_ref(v___x_3746_);
v_msg_3762_ = v_msg_3832_;
v___y_3763_ = v___y_3833_;
v___y_3764_ = v___y_3834_;
v___y_3765_ = v___y_3835_;
v___y_3766_ = v___y_3836_;
goto v___jp_3761_;
}
}
}
else
{
lean_object* v_a_3892_; lean_object* v___x_3894_; uint8_t v_isShared_3895_; uint8_t v_isSharedCheck_3899_; 
lean_dec(v_val_3758_);
lean_dec(v___x_3756_);
lean_dec(v_val_3755_);
lean_dec(v___x_3752_);
lean_dec_ref(v_env_3751_);
lean_dec_ref_known(v___x_3749_, 2);
lean_dec_ref(v___x_3746_);
lean_dec(v_val_3744_);
lean_dec(v_hint_3702_);
lean_dec(v_declName_3701_);
v_a_3892_ = lean_ctor_get(v___x_3759_, 0);
v_isSharedCheck_3899_ = !lean_is_exclusive(v___x_3759_);
if (v_isSharedCheck_3899_ == 0)
{
v___x_3894_ = v___x_3759_;
v_isShared_3895_ = v_isSharedCheck_3899_;
goto v_resetjp_3893_;
}
else
{
lean_inc(v_a_3892_);
lean_dec(v___x_3759_);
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
else
{
lean_dec(v___x_3757_);
lean_dec(v___x_3756_);
lean_dec(v_val_3755_);
lean_dec(v___x_3752_);
lean_dec_ref(v_env_3751_);
lean_dec_ref(v___x_3746_);
lean_dec(v_val_3744_);
lean_dec(v_hint_3702_);
v_extraMsg_3717_ = v___x_3749_;
v___y_3718_ = v_a_3703_;
v___y_3719_ = v_a_3704_;
v___y_3720_ = v_a_3705_;
v___y_3721_ = v_a_3706_;
goto v___jp_3716_;
}
}
else
{
lean_dec(v___x_3754_);
lean_dec(v___x_3752_);
lean_dec_ref(v_env_3751_);
lean_dec_ref(v___x_3746_);
lean_dec(v_val_3744_);
lean_dec(v_hint_3702_);
v_extraMsg_3717_ = v___x_3749_;
v___y_3718_ = v_a_3703_;
v___y_3719_ = v_a_3704_;
v___y_3720_ = v_a_3705_;
v___y_3721_ = v_a_3706_;
goto v___jp_3716_;
}
}
}
else
{
lean_object* v_val_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; 
lean_inc_ref(v_text_x3f_3741_);
lean_dec(v_val_3740_);
lean_dec(v_hint_3702_);
v_val_3900_ = lean_ctor_get(v_text_x3f_3741_, 0);
lean_inc(v_val_3900_);
lean_dec_ref_known(v_text_x3f_3741_, 1);
v___x_3901_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__27, &l_Lean_Linter_checkDeprecated___closed__27_once, _init_l_Lean_Linter_checkDeprecated___closed__27);
v___x_3902_ = l_Lean_stringToMessageData(v_val_3900_);
v___x_3903_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3903_, 0, v___x_3901_);
lean_ctor_set(v___x_3903_, 1, v___x_3902_);
v_extraMsg_3717_ = v___x_3903_;
v___y_3718_ = v_a_3703_;
v___y_3719_ = v_a_3704_;
v___y_3720_ = v_a_3705_;
v___y_3721_ = v_a_3706_;
goto v___jp_3716_;
}
}
else
{
lean_object* v___x_3904_; lean_object* v___x_3906_; 
lean_dec(v___x_3739_);
lean_dec(v_hint_3702_);
lean_dec(v_declName_3701_);
v___x_3904_ = lean_box(0);
if (v_isShared_3713_ == 0)
{
lean_ctor_set(v___x_3712_, 0, v___x_3904_);
v___x_3906_ = v___x_3712_;
goto v_reusejp_3905_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v___x_3904_);
v___x_3906_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3905_;
}
v_reusejp_3905_:
{
return v___x_3906_;
}
}
}
v___jp_3716_:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; 
v___x_3722_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3723_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3724_ = l_Lean_MessageData_ofConstName(v_declName_3701_, v___x_3715_);
v___x_3725_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3725_, 0, v___x_3723_);
lean_ctor_set(v___x_3725_, 1, v___x_3724_);
v___x_3726_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__1, &l_Lean_Linter_checkDeprecated___closed__1_once, _init_l_Lean_Linter_checkDeprecated___closed__1);
v___x_3727_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3725_);
lean_ctor_set(v___x_3727_, 1, v___x_3726_);
v___x_3728_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3728_, 0, v___x_3727_);
lean_ctor_set(v___x_3728_, 1, v_extraMsg_3717_);
v___x_3729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3729_, 0, v___x_3722_);
lean_ctor_set(v___x_3729_, 1, v___x_3728_);
v___x_3730_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41(v___x_3729_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
return v___x_3730_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object* v_declName_3909_, lean_object* v_hint_3910_, lean_object* v_a_3911_, lean_object* v_a_3912_, lean_object* v_a_3913_, lean_object* v_a_3914_, lean_object* v_a_3915_){
_start:
{
lean_object* v_res_3916_; 
v_res_3916_ = l_Lean_Linter_checkDeprecated(v_declName_3909_, v_hint_3910_, v_a_3911_, v_a_3912_, v_a_3913_, v_a_3914_);
lean_dec(v_a_3914_);
lean_dec_ref(v_a_3913_);
lean_dec(v_a_3912_);
lean_dec_ref(v_a_3911_);
return v_res_3916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object* v_o_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_){
_start:
{
lean_object* v___x_3923_; 
v___x_3923_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3917_, v___y_3921_);
return v___x_3923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object* v_o_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_){
_start:
{
lean_object* v_res_3930_; 
v_res_3930_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(v_o_3924_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_);
lean_dec(v___y_3928_);
lean_dec_ref(v___y_3927_);
lean_dec(v___y_3926_);
lean_dec_ref(v___y_3925_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object* v_inst_3931_, lean_object* v_R_3932_, lean_object* v_a_3933_, lean_object* v_b_3934_){
_start:
{
lean_object* v___x_3935_; 
v___x_3935_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v_a_3933_, v_b_3934_);
return v___x_3935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt(lean_object* v_ref_3936_, lean_object* v_declName_3937_, lean_object* v_hint_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_){
_start:
{
lean_object* v_toCold_3944_; lean_object* v_currRecDepth_3945_; lean_object* v_ref_3946_; uint16_t v_optionFlags_3947_; uint8_t v_suppressElabErrors_3948_; uint8_t v_checkDeprecated_3949_; uint8_t v_isRecordingDeps_3950_; lean_object* v_ref_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v_toCold_3944_ = lean_ctor_get(v_a_3941_, 0);
v_currRecDepth_3945_ = lean_ctor_get(v_a_3941_, 1);
v_ref_3946_ = lean_ctor_get(v_a_3941_, 2);
v_optionFlags_3947_ = lean_ctor_get_uint16(v_a_3941_, sizeof(void*)*3);
v_suppressElabErrors_3948_ = lean_ctor_get_uint8(v_a_3941_, sizeof(void*)*3 + 2);
v_checkDeprecated_3949_ = lean_ctor_get_uint8(v_a_3941_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3950_ = lean_ctor_get_uint8(v_a_3941_, sizeof(void*)*3 + 4);
v_ref_3951_ = l_Lean_replaceRef(v_ref_3936_, v_ref_3946_);
lean_inc(v_currRecDepth_3945_);
lean_inc_ref(v_toCold_3944_);
v___x_3952_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3952_, 0, v_toCold_3944_);
lean_ctor_set(v___x_3952_, 1, v_currRecDepth_3945_);
lean_ctor_set(v___x_3952_, 2, v_ref_3951_);
lean_ctor_set_uint16(v___x_3952_, sizeof(void*)*3, v_optionFlags_3947_);
lean_ctor_set_uint8(v___x_3952_, sizeof(void*)*3 + 2, v_suppressElabErrors_3948_);
lean_ctor_set_uint8(v___x_3952_, sizeof(void*)*3 + 3, v_checkDeprecated_3949_);
lean_ctor_set_uint8(v___x_3952_, sizeof(void*)*3 + 4, v_isRecordingDeps_3950_);
v___x_3953_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_ref_3936_, v___x_3952_);
if (lean_obj_tag(v___x_3953_) == 0)
{
lean_object* v_a_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3964_; 
v_a_3954_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3964_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3964_ == 0)
{
v___x_3956_ = v___x_3953_;
v_isShared_3957_ = v_isSharedCheck_3964_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_a_3954_);
lean_dec(v___x_3953_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3964_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
uint8_t v___x_3958_; 
v___x_3958_ = lean_unbox(v_a_3954_);
lean_dec(v_a_3954_);
if (v___x_3958_ == 0)
{
lean_object* v___x_3959_; lean_object* v___x_3961_; 
lean_dec_ref_known(v___x_3952_, 3);
lean_dec(v_hint_3938_);
lean_dec(v_declName_3937_);
v___x_3959_ = lean_box(0);
if (v_isShared_3957_ == 0)
{
lean_ctor_set(v___x_3956_, 0, v___x_3959_);
v___x_3961_ = v___x_3956_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v___x_3959_);
v___x_3961_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
return v___x_3961_;
}
}
else
{
lean_object* v___x_3963_; 
lean_del_object(v___x_3956_);
v___x_3963_ = l_Lean_Linter_checkDeprecated(v_declName_3937_, v_hint_3938_, v_a_3939_, v_a_3940_, v___x_3952_, v_a_3942_);
lean_dec_ref_known(v___x_3952_, 3);
return v___x_3963_;
}
}
}
else
{
lean_object* v_a_3965_; lean_object* v___x_3967_; uint8_t v_isShared_3968_; uint8_t v_isSharedCheck_3972_; 
lean_dec_ref_known(v___x_3952_, 3);
lean_dec(v_hint_3938_);
lean_dec(v_declName_3937_);
v_a_3965_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3972_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3967_ = v___x_3953_;
v_isShared_3968_ = v_isSharedCheck_3972_;
goto v_resetjp_3966_;
}
else
{
lean_inc(v_a_3965_);
lean_dec(v___x_3953_);
v___x_3967_ = lean_box(0);
v_isShared_3968_ = v_isSharedCheck_3972_;
goto v_resetjp_3966_;
}
v_resetjp_3966_:
{
lean_object* v___x_3970_; 
if (v_isShared_3968_ == 0)
{
v___x_3970_ = v___x_3967_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3971_; 
v_reuseFailAlloc_3971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3971_, 0, v_a_3965_);
v___x_3970_ = v_reuseFailAlloc_3971_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
return v___x_3970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object* v_ref_3973_, lean_object* v_declName_3974_, lean_object* v_hint_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_, lean_object* v_a_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Lean_Linter_checkDeprecatedAt(v_ref_3973_, v_declName_3974_, v_hint_3975_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
lean_dec(v_a_3979_);
lean_dec_ref(v_a_3978_);
lean_dec(v_a_3977_);
lean_dec_ref(v_a_3976_);
lean_dec(v_ref_3973_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t v_sz_3982_, size_t v_i_3983_, lean_object* v_bs_3984_){
_start:
{
uint8_t v___x_3985_; 
v___x_3985_ = lean_usize_dec_lt(v_i_3983_, v_sz_3982_);
if (v___x_3985_ == 0)
{
lean_object* v___x_3986_; 
v___x_3986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3986_, 0, v_bs_3984_);
return v___x_3986_;
}
else
{
lean_object* v_v_3987_; lean_object* v___x_3988_; 
v_v_3987_ = lean_array_uget_borrowed(v_bs_3984_, v_i_3983_);
v___x_3988_ = l_Lean_Syntax_getRange_x3f(v_v_3987_, v___x_3985_);
if (lean_obj_tag(v___x_3988_) == 0)
{
lean_object* v___x_3989_; 
lean_dec_ref(v_bs_3984_);
v___x_3989_ = lean_box(0);
return v___x_3989_;
}
else
{
lean_object* v_val_3990_; lean_object* v___x_3991_; lean_object* v_bs_x27_3992_; size_t v___x_3993_; size_t v___x_3994_; lean_object* v___x_3995_; 
v_val_3990_ = lean_ctor_get(v___x_3988_, 0);
lean_inc(v_val_3990_);
lean_dec_ref_known(v___x_3988_, 1);
v___x_3991_ = lean_unsigned_to_nat(0u);
v_bs_x27_3992_ = lean_array_uset(v_bs_3984_, v_i_3983_, v___x_3991_);
v___x_3993_ = ((size_t)1ULL);
v___x_3994_ = lean_usize_add(v_i_3983_, v___x_3993_);
v___x_3995_ = lean_array_uset(v_bs_x27_3992_, v_i_3983_, v_val_3990_);
v_i_3983_ = v___x_3994_;
v_bs_3984_ = v___x_3995_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object* v_sz_3997_, lean_object* v_i_3998_, lean_object* v_bs_3999_){
_start:
{
size_t v_sz_boxed_4000_; size_t v_i_boxed_4001_; lean_object* v_res_4002_; 
v_sz_boxed_4000_ = lean_unbox_usize(v_sz_3997_);
lean_dec(v_sz_3997_);
v_i_boxed_4001_ = lean_unbox_usize(v_i_3998_);
lean_dec(v_i_3998_);
v_res_4002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_boxed_4000_, v_i_boxed_4001_, v_bs_3999_);
return v_res_4002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object* v_whole_4008_, lean_object* v_elems_4009_, lean_object* v_i_4010_, lean_object* v_a_4011_){
_start:
{
lean_object* v_toCold_4016_; lean_object* v_fileMap_4017_; lean_object* v_source_4018_; uint8_t v___x_4019_; lean_object* v___x_4020_; 
v_toCold_4016_ = lean_ctor_get(v_a_4011_, 0);
v_fileMap_4017_ = lean_ctor_get(v_toCold_4016_, 1);
v_source_4018_ = lean_ctor_get(v_fileMap_4017_, 0);
v___x_4019_ = 1;
v___x_4020_ = l_Lean_Syntax_getSubstring_x3f(v_whole_4008_, v___x_4019_, v___x_4019_);
if (lean_obj_tag(v___x_4020_) == 0)
{
lean_dec_ref(v_elems_4009_);
lean_dec(v_whole_4008_);
goto v___jp_4013_;
}
else
{
lean_object* v_val_4021_; lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4091_; 
v_val_4021_ = lean_ctor_get(v___x_4020_, 0);
v_isSharedCheck_4091_ = !lean_is_exclusive(v___x_4020_);
if (v_isSharedCheck_4091_ == 0)
{
v___x_4023_ = v___x_4020_;
v_isShared_4024_ = v_isSharedCheck_4091_;
goto v_resetjp_4022_;
}
else
{
lean_inc(v_val_4021_);
lean_dec(v___x_4020_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4091_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v_str_4025_; uint8_t v___x_4026_; 
v_str_4025_ = lean_ctor_get(v_val_4021_, 0);
lean_inc_ref(v_str_4025_);
lean_dec(v_val_4021_);
v___x_4026_ = lean_string_dec_eq(v_str_4025_, v_source_4018_);
lean_dec_ref(v_str_4025_);
if (v___x_4026_ == 0)
{
lean_del_object(v___x_4023_);
lean_dec_ref(v_elems_4009_);
lean_dec(v_whole_4008_);
goto v___jp_4013_;
}
else
{
lean_object* v___x_4027_; 
v___x_4027_ = l_Lean_Syntax_getRange_x3f(v_whole_4008_, v___x_4019_);
if (lean_obj_tag(v___x_4027_) == 1)
{
lean_object* v_val_4028_; lean_object* v___x_4030_; uint8_t v_isShared_4031_; uint8_t v_isSharedCheck_4088_; 
v_val_4028_ = lean_ctor_get(v___x_4027_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v___x_4027_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4030_ = v___x_4027_;
v_isShared_4031_ = v_isSharedCheck_4088_;
goto v_resetjp_4029_;
}
else
{
lean_inc(v_val_4028_);
lean_dec(v___x_4027_);
v___x_4030_ = lean_box(0);
v_isShared_4031_ = v_isSharedCheck_4088_;
goto v_resetjp_4029_;
}
v_resetjp_4029_:
{
lean_object* v_fst_4033_; lean_object* v_snd_4034_; size_t v_sz_4052_; size_t v___x_4053_; lean_object* v___x_4054_; 
v_sz_4052_ = lean_array_size(v_elems_4009_);
v___x_4053_ = ((size_t)0ULL);
v___x_4054_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_4052_, v___x_4053_, v_elems_4009_);
if (lean_obj_tag(v___x_4054_) == 1)
{
lean_object* v_val_4055_; lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4085_; 
v_val_4055_ = lean_ctor_get(v___x_4054_, 0);
v_isSharedCheck_4085_ = !lean_is_exclusive(v___x_4054_);
if (v_isSharedCheck_4085_ == 0)
{
v___x_4057_ = v___x_4054_;
v_isShared_4058_ = v_isSharedCheck_4085_;
goto v_resetjp_4056_;
}
else
{
lean_inc(v_val_4055_);
lean_dec(v___x_4054_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4085_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
lean_object* v___x_4059_; uint8_t v___x_4060_; 
v___x_4059_ = lean_array_get_size(v_val_4055_);
v___x_4060_ = lean_nat_dec_lt(v_i_4010_, v___x_4059_);
if (v___x_4060_ == 0)
{
lean_object* v___x_4061_; lean_object* v___x_4062_; 
lean_del_object(v___x_4057_);
lean_dec(v_val_4055_);
lean_del_object(v___x_4030_);
lean_dec(v_val_4028_);
lean_del_object(v___x_4023_);
lean_dec(v_whole_4008_);
v___x_4061_ = lean_box(0);
v___x_4062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4062_, 0, v___x_4061_);
return v___x_4062_;
}
else
{
lean_object* v___x_4063_; uint8_t v___x_4064_; 
v___x_4063_ = lean_unsigned_to_nat(1u);
v___x_4064_ = lean_nat_dec_eq(v___x_4059_, v___x_4063_);
if (v___x_4064_ == 0)
{
lean_object* v___x_4065_; lean_object* v___x_4066_; uint8_t v___x_4067_; 
lean_del_object(v___x_4057_);
v___x_4065_ = lean_array_fget_borrowed(v_val_4055_, v_i_4010_);
v___x_4066_ = lean_nat_add(v_i_4010_, v___x_4063_);
v___x_4067_ = lean_nat_dec_lt(v___x_4066_, v___x_4059_);
if (v___x_4067_ == 0)
{
lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v_stop_4071_; lean_object* v_stop_4072_; 
lean_inc(v___x_4065_);
lean_dec(v___x_4066_);
v___x_4068_ = l_Lean_Syntax_instInhabitedRange_default;
v___x_4069_ = lean_nat_sub(v_i_4010_, v___x_4063_);
v___x_4070_ = lean_array_get(v___x_4068_, v_val_4055_, v___x_4069_);
lean_dec(v___x_4069_);
lean_dec(v_val_4055_);
v_stop_4071_ = lean_ctor_get(v___x_4070_, 1);
lean_inc(v_stop_4071_);
lean_dec(v___x_4070_);
v_stop_4072_ = lean_ctor_get(v___x_4065_, 1);
lean_inc(v_stop_4072_);
lean_dec(v___x_4065_);
v_fst_4033_ = v_stop_4071_;
v_snd_4034_ = v_stop_4072_;
goto v___jp_4032_;
}
else
{
lean_object* v_start_4073_; lean_object* v___x_4074_; lean_object* v_start_4075_; 
v_start_4073_ = lean_ctor_get(v___x_4065_, 0);
lean_inc(v_start_4073_);
v___x_4074_ = lean_array_fget(v_val_4055_, v___x_4066_);
lean_dec(v___x_4066_);
lean_dec(v_val_4055_);
v_start_4075_ = lean_ctor_get(v___x_4074_, 0);
lean_inc(v_start_4075_);
lean_dec(v___x_4074_);
v_fst_4033_ = v_start_4073_;
v_snd_4034_ = v_start_4075_;
goto v___jp_4032_;
}
}
else
{
lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4079_; 
lean_dec(v_val_4055_);
lean_del_object(v___x_4030_);
lean_dec(v_val_4028_);
lean_del_object(v___x_4023_);
v___x_4076_ = lean_box(0);
v___x_4077_ = ((lean_object*)(l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1));
if (v_isShared_4058_ == 0)
{
lean_ctor_set(v___x_4057_, 0, v_whole_4008_);
v___x_4079_ = v___x_4057_;
goto v_reusejp_4078_;
}
else
{
lean_object* v_reuseFailAlloc_4084_; 
v_reuseFailAlloc_4084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4084_, 0, v_whole_4008_);
v___x_4079_ = v_reuseFailAlloc_4084_;
goto v_reusejp_4078_;
}
v_reusejp_4078_:
{
uint8_t v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4080_ = 0;
v___x_4081_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4081_, 0, v___x_4077_);
lean_ctor_set(v___x_4081_, 1, v___x_4079_);
lean_ctor_set(v___x_4081_, 2, v___x_4076_);
lean_ctor_set_uint8(v___x_4081_, sizeof(void*)*3, v___x_4080_);
v___x_4082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4082_, 0, v___x_4081_);
v___x_4083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4083_, 0, v___x_4082_);
return v___x_4083_;
}
}
}
}
}
else
{
lean_object* v___x_4086_; lean_object* v___x_4087_; 
lean_dec(v___x_4054_);
lean_del_object(v___x_4030_);
lean_dec(v_val_4028_);
lean_del_object(v___x_4023_);
lean_dec(v_whole_4008_);
v___x_4086_ = lean_box(0);
v___x_4087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4087_, 0, v___x_4086_);
return v___x_4087_;
}
v___jp_4032_:
{
lean_object* v_start_4035_; lean_object* v_stop_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4044_; 
v_start_4035_ = lean_ctor_get(v_val_4028_, 0);
lean_inc(v_start_4035_);
v_stop_4036_ = lean_ctor_get(v_val_4028_, 1);
lean_inc(v_stop_4036_);
lean_dec(v_val_4028_);
v___x_4037_ = lean_string_utf8_extract(v_source_4018_, v_start_4035_, v_fst_4033_);
lean_dec(v_fst_4033_);
lean_dec(v_start_4035_);
v___x_4038_ = lean_string_utf8_extract(v_source_4018_, v_snd_4034_, v_stop_4036_);
lean_dec(v_stop_4036_);
lean_dec(v_snd_4034_);
v___x_4039_ = lean_string_append(v___x_4037_, v___x_4038_);
lean_dec_ref(v___x_4038_);
v___x_4040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
v___x_4041_ = lean_box(0);
v___x_4042_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4042_, 0, v___x_4040_);
lean_ctor_set(v___x_4042_, 1, v___x_4041_);
lean_ctor_set(v___x_4042_, 2, v___x_4041_);
lean_ctor_set(v___x_4042_, 3, v___x_4041_);
lean_ctor_set(v___x_4042_, 4, v___x_4041_);
lean_ctor_set(v___x_4042_, 5, v___x_4041_);
if (v_isShared_4031_ == 0)
{
lean_ctor_set(v___x_4030_, 0, v_whole_4008_);
v___x_4044_ = v___x_4030_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4051_; 
v_reuseFailAlloc_4051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4051_, 0, v_whole_4008_);
v___x_4044_ = v_reuseFailAlloc_4051_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
uint8_t v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4048_; 
v___x_4045_ = 0;
v___x_4046_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4046_, 0, v___x_4042_);
lean_ctor_set(v___x_4046_, 1, v___x_4044_);
lean_ctor_set(v___x_4046_, 2, v___x_4041_);
lean_ctor_set_uint8(v___x_4046_, sizeof(void*)*3, v___x_4045_);
if (v_isShared_4024_ == 0)
{
lean_ctor_set(v___x_4023_, 0, v___x_4046_);
v___x_4048_ = v___x_4023_;
goto v_reusejp_4047_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v___x_4046_);
v___x_4048_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4047_;
}
v_reusejp_4047_:
{
lean_object* v___x_4049_; 
v___x_4049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4049_, 0, v___x_4048_);
return v___x_4049_;
}
}
}
}
}
else
{
lean_object* v___x_4089_; lean_object* v___x_4090_; 
lean_dec(v___x_4027_);
lean_del_object(v___x_4023_);
lean_dec_ref(v_elems_4009_);
lean_dec(v_whole_4008_);
v___x_4089_ = lean_box(0);
v___x_4090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4089_);
return v___x_4090_;
}
}
}
}
v___jp_4013_:
{
lean_object* v___x_4014_; lean_object* v___x_4015_; 
v___x_4014_ = lean_box(0);
v___x_4015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4015_, 0, v___x_4014_);
return v___x_4015_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object* v_whole_4092_, lean_object* v_elems_4093_, lean_object* v_i_4094_, lean_object* v_a_4095_, lean_object* v_a_4096_){
_start:
{
lean_object* v_res_4097_; 
v_res_4097_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4092_, v_elems_4093_, v_i_4094_, v_a_4095_);
lean_dec_ref(v_a_4095_);
lean_dec(v_i_4094_);
return v_res_4097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion(lean_object* v_whole_4098_, lean_object* v_elems_4099_, lean_object* v_i_4100_, lean_object* v_a_4101_, lean_object* v_a_4102_){
_start:
{
lean_object* v___x_4104_; 
v___x_4104_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4098_, v_elems_4099_, v_i_4100_, v_a_4101_);
return v___x_4104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___boxed(lean_object* v_whole_4105_, lean_object* v_elems_4106_, lean_object* v_i_4107_, lean_object* v_a_4108_, lean_object* v_a_4109_, lean_object* v_a_4110_){
_start:
{
lean_object* v_res_4111_; 
v_res_4111_ = l_Lean_Linter_mkListRemovalSuggestion(v_whole_4105_, v_elems_4106_, v_i_4107_, v_a_4108_, v_a_4109_);
lean_dec(v_a_4109_);
lean_dec_ref(v_a_4108_);
lean_dec(v_i_4107_);
return v_res_4111_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(lean_object* v_declName_4112_, lean_object* v_as_4113_, size_t v_i_4114_, size_t v_stop_4115_){
_start:
{
uint8_t v___x_4116_; 
v___x_4116_ = lean_usize_dec_eq(v_i_4114_, v_stop_4115_);
if (v___x_4116_ == 0)
{
lean_object* v___x_4117_; lean_object* v_projFn_4118_; uint8_t v___x_4119_; 
v___x_4117_ = lean_array_uget_borrowed(v_as_4113_, v_i_4114_);
v_projFn_4118_ = lean_ctor_get(v___x_4117_, 1);
v___x_4119_ = lean_name_eq(v_projFn_4118_, v_declName_4112_);
if (v___x_4119_ == 0)
{
size_t v___x_4120_; size_t v___x_4121_; 
v___x_4120_ = ((size_t)1ULL);
v___x_4121_ = lean_usize_add(v_i_4114_, v___x_4120_);
v_i_4114_ = v___x_4121_;
goto _start;
}
else
{
return v___x_4119_;
}
}
else
{
uint8_t v___x_4123_; 
v___x_4123_ = 0;
return v___x_4123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0___boxed(lean_object* v_declName_4124_, lean_object* v_as_4125_, lean_object* v_i_4126_, lean_object* v_stop_4127_){
_start:
{
size_t v_i_boxed_4128_; size_t v_stop_boxed_4129_; uint8_t v_res_4130_; lean_object* v_r_4131_; 
v_i_boxed_4128_ = lean_unbox_usize(v_i_4126_);
lean_dec(v_i_4126_);
v_stop_boxed_4129_ = lean_unbox_usize(v_stop_4127_);
lean_dec(v_stop_4127_);
v_res_4130_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4124_, v_as_4125_, v_i_boxed_4128_, v_stop_boxed_4129_);
lean_dec_ref(v_as_4125_);
lean_dec(v_declName_4124_);
v_r_4131_ = lean_box(v_res_4130_);
return v_r_4131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(lean_object* v_env_4132_, lean_object* v_declName_4133_){
_start:
{
lean_object* v___y_4157_; lean_object* v___x_4174_; 
lean_inc(v_declName_4133_);
lean_inc_ref(v_env_4132_);
v___x_4174_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_4132_, v_declName_4133_);
if (lean_obj_tag(v___x_4174_) == 0)
{
lean_inc(v_declName_4133_);
v___y_4157_ = v_declName_4133_;
goto v___jp_4156_;
}
else
{
lean_object* v_val_4175_; lean_object* v_ctorName_4176_; 
v_val_4175_ = lean_ctor_get(v___x_4174_, 0);
lean_inc(v_val_4175_);
lean_dec_ref_known(v___x_4174_, 1);
v_ctorName_4176_ = lean_ctor_get(v_val_4175_, 0);
lean_inc(v_ctorName_4176_);
lean_dec(v_val_4175_);
v___y_4157_ = v_ctorName_4176_;
goto v___jp_4156_;
}
v___jp_4134_:
{
lean_object* v_structName_4135_; lean_object* v___x_4136_; 
v_structName_4135_ = l_Lean_Name_getPrefix(v_declName_4133_);
lean_inc(v_structName_4135_);
v___x_4136_ = l_Lean_getStructureInfo_x3f(v_env_4132_, v_structName_4135_);
if (lean_obj_tag(v___x_4136_) == 0)
{
lean_object* v___x_4137_; 
lean_dec(v_structName_4135_);
lean_dec(v_declName_4133_);
v___x_4137_ = lean_box(0);
return v___x_4137_;
}
else
{
lean_object* v_val_4138_; lean_object* v___x_4140_; uint8_t v_isShared_4141_; uint8_t v_isSharedCheck_4155_; 
v_val_4138_ = lean_ctor_get(v___x_4136_, 0);
v_isSharedCheck_4155_ = !lean_is_exclusive(v___x_4136_);
if (v_isSharedCheck_4155_ == 0)
{
v___x_4140_ = v___x_4136_;
v_isShared_4141_ = v_isSharedCheck_4155_;
goto v_resetjp_4139_;
}
else
{
lean_inc(v_val_4138_);
lean_dec(v___x_4136_);
v___x_4140_ = lean_box(0);
v_isShared_4141_ = v_isSharedCheck_4155_;
goto v_resetjp_4139_;
}
v_resetjp_4139_:
{
lean_object* v_parentInfo_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; uint8_t v___x_4145_; 
v_parentInfo_4142_ = lean_ctor_get(v_val_4138_, 3);
lean_inc_ref(v_parentInfo_4142_);
lean_dec(v_val_4138_);
v___x_4143_ = lean_unsigned_to_nat(0u);
v___x_4144_ = lean_array_get_size(v_parentInfo_4142_);
v___x_4145_ = lean_nat_dec_lt(v___x_4143_, v___x_4144_);
if (v___x_4145_ == 0)
{
lean_object* v___x_4146_; 
lean_dec_ref(v_parentInfo_4142_);
lean_del_object(v___x_4140_);
lean_dec(v_structName_4135_);
lean_dec(v_declName_4133_);
v___x_4146_ = lean_box(0);
return v___x_4146_;
}
else
{
if (v___x_4145_ == 0)
{
lean_object* v___x_4147_; 
lean_dec_ref(v_parentInfo_4142_);
lean_del_object(v___x_4140_);
lean_dec(v_structName_4135_);
lean_dec(v_declName_4133_);
v___x_4147_ = lean_box(0);
return v___x_4147_;
}
else
{
size_t v___x_4148_; size_t v___x_4149_; uint8_t v___x_4150_; 
v___x_4148_ = ((size_t)0ULL);
v___x_4149_ = lean_usize_of_nat(v___x_4144_);
v___x_4150_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4133_, v_parentInfo_4142_, v___x_4148_, v___x_4149_);
lean_dec_ref(v_parentInfo_4142_);
lean_dec(v_declName_4133_);
if (v___x_4150_ == 0)
{
lean_object* v___x_4151_; 
lean_del_object(v___x_4140_);
lean_dec(v_structName_4135_);
v___x_4151_ = lean_box(0);
return v___x_4151_;
}
else
{
lean_object* v___x_4153_; 
if (v_isShared_4141_ == 0)
{
lean_ctor_set(v___x_4140_, 0, v_structName_4135_);
v___x_4153_ = v___x_4140_;
goto v_reusejp_4152_;
}
else
{
lean_object* v_reuseFailAlloc_4154_; 
v_reuseFailAlloc_4154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4154_, 0, v_structName_4135_);
v___x_4153_ = v_reuseFailAlloc_4154_;
goto v_reusejp_4152_;
}
v_reusejp_4152_:
{
return v___x_4153_;
}
}
}
}
}
}
}
v___jp_4156_:
{
uint8_t v___x_4158_; lean_object* v___x_4159_; 
v___x_4158_ = 0;
lean_inc_ref(v_env_4132_);
v___x_4159_ = l_Lean_Environment_findAsync_x3f(v_env_4132_, v___y_4157_, v___x_4158_);
if (lean_obj_tag(v___x_4159_) == 1)
{
lean_object* v_val_4160_; lean_object* v___x_4162_; uint8_t v_isShared_4163_; uint8_t v_isSharedCheck_4173_; 
v_val_4160_ = lean_ctor_get(v___x_4159_, 0);
v_isSharedCheck_4173_ = !lean_is_exclusive(v___x_4159_);
if (v_isSharedCheck_4173_ == 0)
{
v___x_4162_ = v___x_4159_;
v_isShared_4163_ = v_isSharedCheck_4173_;
goto v_resetjp_4161_;
}
else
{
lean_inc(v_val_4160_);
lean_dec(v___x_4159_);
v___x_4162_ = lean_box(0);
v_isShared_4163_ = v_isSharedCheck_4173_;
goto v_resetjp_4161_;
}
v_resetjp_4161_:
{
uint8_t v_kind_4164_; uint8_t v___x_4165_; uint8_t v___x_4166_; 
v_kind_4164_ = lean_ctor_get_uint8(v_val_4160_, sizeof(void*)*3);
v___x_4165_ = 6;
v___x_4166_ = l_Lean_instBEqConstantKind_beq(v_kind_4164_, v___x_4165_);
if (v___x_4166_ == 0)
{
lean_del_object(v___x_4162_);
lean_dec(v_val_4160_);
goto v___jp_4134_;
}
else
{
lean_object* v___x_4167_; 
v___x_4167_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_4160_);
if (lean_obj_tag(v___x_4167_) == 6)
{
lean_object* v_val_4168_; lean_object* v_induct_4169_; lean_object* v___x_4171_; 
lean_dec(v_declName_4133_);
lean_dec_ref(v_env_4132_);
v_val_4168_ = lean_ctor_get(v___x_4167_, 0);
lean_inc_ref(v_val_4168_);
lean_dec_ref_known(v___x_4167_, 1);
v_induct_4169_ = lean_ctor_get(v_val_4168_, 1);
lean_inc(v_induct_4169_);
lean_dec_ref(v_val_4168_);
if (v_isShared_4163_ == 0)
{
lean_ctor_set(v___x_4162_, 0, v_induct_4169_);
v___x_4171_ = v___x_4162_;
goto v_reusejp_4170_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v_induct_4169_);
v___x_4171_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4170_;
}
v_reusejp_4170_:
{
return v___x_4171_;
}
}
else
{
lean_dec_ref(v___x_4167_);
lean_del_object(v___x_4162_);
goto v___jp_4134_;
}
}
}
}
else
{
lean_dec(v___x_4159_);
goto v___jp_4134_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(lean_object* v_env_4177_, uint8_t v___x_4178_, lean_object* v_n_4179_){
_start:
{
uint8_t v___x_4180_; 
lean_inc(v_n_4179_);
lean_inc_ref(v_env_4177_);
v___x_4180_ = l_Lean_Linter_isDeprecated(v_env_4177_, v_n_4179_);
if (v___x_4180_ == 0)
{
lean_object* v___x_4181_; 
lean_inc_ref(v_env_4177_);
v___x_4181_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_4177_, v_n_4179_);
if (lean_obj_tag(v___x_4181_) == 0)
{
lean_dec_ref(v_env_4177_);
return v___x_4180_;
}
else
{
lean_object* v_val_4182_; uint8_t v___x_4183_; 
v_val_4182_ = lean_ctor_get(v___x_4181_, 0);
lean_inc(v_val_4182_);
lean_dec_ref_known(v___x_4181_, 1);
v___x_4183_ = l_Lean_Linter_isDeprecated(v_env_4177_, v_val_4182_);
return v___x_4183_;
}
}
else
{
lean_dec(v_n_4179_);
lean_dec_ref(v_env_4177_);
return v___x_4178_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed(lean_object* v_env_4184_, lean_object* v___x_4185_, lean_object* v_n_4186_){
_start:
{
uint8_t v___x_3715__boxed_4187_; uint8_t v_res_4188_; lean_object* v_r_4189_; 
v___x_3715__boxed_4187_ = lean_unbox(v___x_4185_);
v_res_4188_ = l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(v_env_4184_, v___x_3715__boxed_4187_, v_n_4186_);
v_r_4189_ = lean_box(v_res_4188_);
return v_r_4189_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1(void){
_start:
{
lean_object* v___x_4191_; lean_object* v___x_4192_; 
v___x_4191_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0));
v___x_4192_ = l_Lean_stringToMessageData(v___x_4191_);
return v___x_4192_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3(void){
_start:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; 
v___x_4194_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2));
v___x_4195_ = l_Lean_stringToMessageData(v___x_4194_);
return v___x_4195_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5(void){
_start:
{
lean_object* v___x_4197_; lean_object* v___x_4198_; 
v___x_4197_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4));
v___x_4198_ = l_Lean_stringToMessageData(v___x_4197_);
return v___x_4198_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7(void){
_start:
{
lean_object* v___x_4200_; lean_object* v___x_4201_; 
v___x_4200_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6));
v___x_4201_ = l_Lean_stringToMessageData(v___x_4200_);
return v___x_4201_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9(void){
_start:
{
lean_object* v___x_4203_; lean_object* v___x_4204_; 
v___x_4203_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8));
v___x_4204_ = l_Lean_stringToMessageData(v___x_4203_);
return v___x_4204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object* v_ref_4205_, lean_object* v_declName_4206_, lean_object* v_attrName_4207_, lean_object* v_removal_x3f_4208_, lean_object* v_a_4209_, lean_object* v_a_4210_, lean_object* v_a_4211_, lean_object* v_a_4212_){
_start:
{
lean_object* v_toCold_4214_; lean_object* v_currRecDepth_4215_; lean_object* v_ref_4216_; uint16_t v_optionFlags_4217_; uint8_t v_suppressElabErrors_4218_; uint8_t v_checkDeprecated_4219_; uint8_t v_isRecordingDeps_4220_; lean_object* v_ref_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v_a_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4324_; 
v_toCold_4214_ = lean_ctor_get(v_a_4211_, 0);
v_currRecDepth_4215_ = lean_ctor_get(v_a_4211_, 1);
v_ref_4216_ = lean_ctor_get(v_a_4211_, 2);
v_optionFlags_4217_ = lean_ctor_get_uint16(v_a_4211_, sizeof(void*)*3);
v_suppressElabErrors_4218_ = lean_ctor_get_uint8(v_a_4211_, sizeof(void*)*3 + 2);
v_checkDeprecated_4219_ = lean_ctor_get_uint8(v_a_4211_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4220_ = lean_ctor_get_uint8(v_a_4211_, sizeof(void*)*3 + 4);
v_ref_4221_ = l_Lean_replaceRef(v_ref_4205_, v_ref_4216_);
lean_inc(v_currRecDepth_4215_);
lean_inc_ref(v_toCold_4214_);
v___x_4222_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4222_, 0, v_toCold_4214_);
lean_ctor_set(v___x_4222_, 1, v_currRecDepth_4215_);
lean_ctor_set(v___x_4222_, 2, v_ref_4221_);
lean_ctor_set_uint16(v___x_4222_, sizeof(void*)*3, v_optionFlags_4217_);
lean_ctor_set_uint8(v___x_4222_, sizeof(void*)*3 + 2, v_suppressElabErrors_4218_);
lean_ctor_set_uint8(v___x_4222_, sizeof(void*)*3 + 3, v_checkDeprecated_4219_);
lean_ctor_set_uint8(v___x_4222_, sizeof(void*)*3 + 4, v_isRecordingDeps_4220_);
v___x_4223_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_4209_, v_a_4210_, v___x_4222_, v_a_4212_);
v_a_4224_ = lean_ctor_get(v___x_4223_, 0);
v_isSharedCheck_4324_ = !lean_is_exclusive(v___x_4223_);
if (v_isSharedCheck_4324_ == 0)
{
v___x_4226_ = v___x_4223_;
v_isShared_4227_ = v_isSharedCheck_4324_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_a_4224_);
lean_dec(v___x_4223_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4324_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4228_; uint8_t v___x_4229_; 
v___x_4228_ = l_Lean_Linter_linter_deprecated;
v___x_4229_ = l_Lean_Linter_getLinterValue(v___x_4228_, v_a_4224_);
lean_dec(v_a_4224_);
if (v___x_4229_ == 0)
{
lean_object* v___x_4230_; lean_object* v___x_4232_; 
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
lean_dec(v_ref_4205_);
v___x_4230_ = lean_box(0);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 0, v___x_4230_);
v___x_4232_ = v___x_4226_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4233_; 
v_reuseFailAlloc_4233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4233_, 0, v___x_4230_);
v___x_4232_ = v_reuseFailAlloc_4233_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
return v___x_4232_;
}
}
else
{
lean_object* v___x_4234_; lean_object* v___x_4235_; uint8_t v___x_4236_; lean_object* v_hint_4238_; lean_object* v___y_4239_; lean_object* v___y_4240_; lean_object* v___y_4241_; lean_object* v___y_4242_; uint8_t v_a_4263_; 
v___x_4234_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4222_);
v___x_4235_ = l_Lean_Linter_linter_deprecated_automationAttr;
v___x_4236_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_4234_, v___x_4235_);
lean_dec_ref(v___x_4234_);
if (v___x_4236_ == 0)
{
lean_object* v___x_4281_; lean_object* v___x_4283_; 
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
lean_dec(v_ref_4205_);
v___x_4281_ = lean_box(0);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 0, v___x_4281_);
v___x_4283_ = v___x_4226_;
goto v_reusejp_4282_;
}
else
{
lean_object* v_reuseFailAlloc_4284_; 
v_reuseFailAlloc_4284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4284_, 0, v___x_4281_);
v___x_4283_ = v_reuseFailAlloc_4284_;
goto v_reusejp_4282_;
}
v_reusejp_4282_:
{
return v___x_4283_;
}
}
else
{
lean_object* v___x_4285_; 
v___x_4285_ = l_Lean_Syntax_getHeadInfo(v_ref_4205_);
if (lean_obj_tag(v___x_4285_) == 0)
{
lean_object* v___x_4286_; lean_object* v_env_4287_; uint8_t v___x_4288_; 
lean_dec_ref_known(v___x_4285_, 4);
v___x_4286_ = lean_st_ref_get(v_a_4212_);
v_env_4287_ = lean_ctor_get(v___x_4286_, 0);
lean_inc_ref_n(v_env_4287_, 2);
lean_dec(v___x_4286_);
lean_inc(v_declName_4206_);
v___x_4288_ = l_Lean_Linter_isDeprecated(v_env_4287_, v_declName_4206_);
if (v___x_4288_ == 0)
{
lean_object* v___x_4289_; lean_object* v___x_4291_; 
lean_dec_ref(v_env_4287_);
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
lean_dec(v_ref_4205_);
v___x_4289_ = lean_box(0);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 0, v___x_4289_);
v___x_4291_ = v___x_4226_;
goto v_reusejp_4290_;
}
else
{
lean_object* v_reuseFailAlloc_4292_; 
v_reuseFailAlloc_4292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4292_, 0, v___x_4289_);
v___x_4291_ = v_reuseFailAlloc_4292_;
goto v_reusejp_4290_;
}
v_reusejp_4290_:
{
return v___x_4291_;
}
}
else
{
lean_object* v___x_4293_; lean_object* v___f_4294_; lean_object* v___x_4295_; 
lean_del_object(v___x_4226_);
v___x_4293_ = lean_box(v___x_4236_);
v___f_4294_ = lean_alloc_closure((void*)(l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4294_, 0, v_env_4287_);
lean_closure_set(v___f_4294_, 1, v___x_4293_);
lean_inc(v_declName_4206_);
v___x_4295_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_4207_, v___f_4294_, v_declName_4206_, v_ref_4205_, v___x_4222_, v_a_4212_);
if (lean_obj_tag(v___x_4295_) == 0)
{
lean_object* v_a_4296_; lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4306_; 
v_a_4296_ = lean_ctor_get(v___x_4295_, 0);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4298_ = v___x_4295_;
v_isShared_4299_ = v_isSharedCheck_4306_;
goto v_resetjp_4297_;
}
else
{
lean_inc(v_a_4296_);
lean_dec(v___x_4295_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4306_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
uint8_t v___x_4300_; 
v___x_4300_ = lean_unbox(v_a_4296_);
if (v___x_4300_ == 0)
{
uint8_t v___x_4301_; 
lean_del_object(v___x_4298_);
v___x_4301_ = lean_unbox(v_a_4296_);
lean_dec(v_a_4296_);
v_a_4263_ = v___x_4301_;
goto v___jp_4262_;
}
else
{
lean_object* v___x_4302_; lean_object* v___x_4304_; 
lean_dec(v_a_4296_);
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
v___x_4302_ = lean_box(0);
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 0, v___x_4302_);
v___x_4304_ = v___x_4298_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v___x_4302_);
v___x_4304_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
return v___x_4304_;
}
}
}
}
else
{
lean_object* v_a_4307_; lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4319_; 
v_a_4307_ = lean_ctor_get(v___x_4295_, 0);
v_isSharedCheck_4319_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4319_ == 0)
{
v___x_4309_ = v___x_4295_;
v_isShared_4310_ = v_isSharedCheck_4319_;
goto v_resetjp_4308_;
}
else
{
lean_inc(v_a_4307_);
lean_dec(v___x_4295_);
v___x_4309_ = lean_box(0);
v_isShared_4310_ = v_isSharedCheck_4319_;
goto v_resetjp_4308_;
}
v_resetjp_4308_:
{
uint8_t v___x_4311_; 
v___x_4311_ = l_Lean_Exception_isInterrupt(v_a_4307_);
if (v___x_4311_ == 0)
{
uint8_t v___x_4312_; 
lean_inc(v_a_4307_);
v___x_4312_ = l_Lean_Exception_isRuntime(v_a_4307_);
if (v___x_4312_ == 0)
{
lean_del_object(v___x_4309_);
lean_dec(v_a_4307_);
v_a_4263_ = v___x_4312_;
goto v___jp_4262_;
}
else
{
lean_object* v___x_4314_; 
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
if (v_isShared_4310_ == 0)
{
v___x_4314_ = v___x_4309_;
goto v_reusejp_4313_;
}
else
{
lean_object* v_reuseFailAlloc_4315_; 
v_reuseFailAlloc_4315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4315_, 0, v_a_4307_);
v___x_4314_ = v_reuseFailAlloc_4315_;
goto v_reusejp_4313_;
}
v_reusejp_4313_:
{
return v___x_4314_;
}
}
}
else
{
lean_object* v___x_4317_; 
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
if (v_isShared_4310_ == 0)
{
v___x_4317_ = v___x_4309_;
goto v_reusejp_4316_;
}
else
{
lean_object* v_reuseFailAlloc_4318_; 
v_reuseFailAlloc_4318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4318_, 0, v_a_4307_);
v___x_4317_ = v_reuseFailAlloc_4318_;
goto v_reusejp_4316_;
}
v_reusejp_4316_:
{
return v___x_4317_;
}
}
}
}
}
}
else
{
lean_object* v___x_4320_; lean_object* v___x_4322_; 
lean_dec(v___x_4285_);
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_removal_x3f_4208_);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
lean_dec(v_ref_4205_);
v___x_4320_ = lean_box(0);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 0, v___x_4320_);
v___x_4322_ = v___x_4226_;
goto v_reusejp_4321_;
}
else
{
lean_object* v_reuseFailAlloc_4323_; 
v_reuseFailAlloc_4323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4323_, 0, v___x_4320_);
v___x_4322_ = v_reuseFailAlloc_4323_;
goto v_reusejp_4321_;
}
v_reusejp_4321_:
{
return v___x_4322_;
}
}
}
v___jp_4237_:
{
lean_object* v_name_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; 
v_name_4243_ = lean_ctor_get(v___x_4235_, 0);
v___x_4244_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4245_ = l_Lean_MessageData_ofConstName(v_declName_4206_, v___x_4236_);
v___x_4246_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4246_, 0, v___x_4244_);
lean_ctor_set(v___x_4246_, 1, v___x_4245_);
v___x_4247_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1);
v___x_4248_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4248_, 0, v___x_4246_);
lean_ctor_set(v___x_4248_, 1, v___x_4247_);
v___x_4249_ = l_Lean_MessageData_ofName(v_attrName_4207_);
v___x_4250_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4250_, 0, v___x_4248_);
lean_ctor_set(v___x_4250_, 1, v___x_4249_);
v___x_4251_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3);
v___x_4252_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4252_, 0, v___x_4250_);
lean_ctor_set(v___x_4252_, 1, v___x_4251_);
v___x_4253_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4253_, 0, v___x_4252_);
lean_ctor_set(v___x_4253_, 1, v_hint_4238_);
v___x_4254_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5);
lean_inc(v_name_4243_);
v___x_4255_ = l_Lean_MessageData_ofName(v_name_4243_);
v___x_4256_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4254_);
lean_ctor_set(v___x_4256_, 1, v___x_4255_);
v___x_4257_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7);
v___x_4258_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4256_);
lean_ctor_set(v___x_4258_, 1, v___x_4257_);
v___x_4259_ = l_Lean_MessageData_note(v___x_4258_);
v___x_4260_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4260_, 0, v___x_4253_);
lean_ctor_set(v___x_4260_, 1, v___x_4259_);
v___x_4261_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__23_spec__29_spec__35_spec__41(v___x_4260_, v___y_4239_, v___y_4240_, v___y_4241_, v___y_4242_);
lean_dec_ref(v___y_4241_);
return v___x_4261_;
}
v___jp_4262_:
{
if (lean_obj_tag(v_removal_x3f_4208_) == 0)
{
lean_object* v___x_4264_; 
v___x_4264_ = l_Lean_MessageData_nil;
v_hint_4238_ = v___x_4264_;
v___y_4239_ = v_a_4209_;
v___y_4240_ = v_a_4210_;
v___y_4241_ = v___x_4222_;
v___y_4242_ = v_a_4212_;
goto v___jp_4237_;
}
else
{
lean_object* v_val_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v_val_4265_ = lean_ctor_get(v_removal_x3f_4208_, 0);
lean_inc(v_val_4265_);
lean_dec_ref_known(v_removal_x3f_4208_, 1);
v___x_4266_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9);
v___x_4267_ = lean_unsigned_to_nat(1u);
v___x_4268_ = lean_mk_empty_array_with_capacity(v___x_4267_);
v___x_4269_ = lean_array_push(v___x_4268_, v_val_4265_);
v___x_4270_ = lean_box(0);
v___x_4271_ = l_Lean_MessageData_hint(v___x_4266_, v___x_4269_, v___x_4270_, v___x_4270_, v_a_4263_, v___x_4222_, v_a_4212_);
lean_dec_ref(v___x_4269_);
if (lean_obj_tag(v___x_4271_) == 0)
{
lean_object* v_a_4272_; 
v_a_4272_ = lean_ctor_get(v___x_4271_, 0);
lean_inc(v_a_4272_);
lean_dec_ref_known(v___x_4271_, 1);
v_hint_4238_ = v_a_4272_;
v___y_4239_ = v_a_4209_;
v___y_4240_ = v_a_4210_;
v___y_4241_ = v___x_4222_;
v___y_4242_ = v_a_4212_;
goto v___jp_4237_;
}
else
{
lean_object* v_a_4273_; lean_object* v___x_4275_; uint8_t v_isShared_4276_; uint8_t v_isSharedCheck_4280_; 
lean_dec_ref_known(v___x_4222_, 3);
lean_dec(v_attrName_4207_);
lean_dec(v_declName_4206_);
v_a_4273_ = lean_ctor_get(v___x_4271_, 0);
v_isSharedCheck_4280_ = !lean_is_exclusive(v___x_4271_);
if (v_isSharedCheck_4280_ == 0)
{
v___x_4275_ = v___x_4271_;
v_isShared_4276_ = v_isSharedCheck_4280_;
goto v_resetjp_4274_;
}
else
{
lean_inc(v_a_4273_);
lean_dec(v___x_4271_);
v___x_4275_ = lean_box(0);
v_isShared_4276_ = v_isSharedCheck_4280_;
goto v_resetjp_4274_;
}
v_resetjp_4274_:
{
lean_object* v___x_4278_; 
if (v_isShared_4276_ == 0)
{
v___x_4278_ = v___x_4275_;
goto v_reusejp_4277_;
}
else
{
lean_object* v_reuseFailAlloc_4279_; 
v_reuseFailAlloc_4279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4279_, 0, v_a_4273_);
v___x_4278_ = v_reuseFailAlloc_4279_;
goto v_reusejp_4277_;
}
v_reusejp_4277_:
{
return v___x_4278_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object* v_ref_4325_, lean_object* v_declName_4326_, lean_object* v_attrName_4327_, lean_object* v_removal_x3f_4328_, lean_object* v_a_4329_, lean_object* v_a_4330_, lean_object* v_a_4331_, lean_object* v_a_4332_, lean_object* v_a_4333_){
_start:
{
lean_object* v_res_4334_; 
v_res_4334_ = l_Lean_Linter_checkDeprecatedAutomationAttr(v_ref_4325_, v_declName_4326_, v_attrName_4327_, v_removal_x3f_4328_, v_a_4329_, v_a_4330_, v_a_4331_, v_a_4332_);
lean_dec(v_a_4332_);
lean_dec_ref(v_a_4331_);
lean_dec(v_a_4330_);
lean_dec_ref(v_a_4329_);
return v_res_4334_;
}
}
static uint64_t _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4341_; uint64_t v___x_4342_; 
v___x_4341_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4342_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4341_);
return v___x_4342_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; 
v___x_4343_ = lean_uint64_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4344_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4345_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4345_, 0, v___x_4344_);
lean_ctor_set_uint64(v___x_4345_, sizeof(void*)*1, v___x_4343_);
return v___x_4345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object* v___x_4346_, lean_object* v_ref_4347_, lean_object* v_declName_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_){
_start:
{
lean_object* v___x_4352_; uint8_t v___x_4353_; uint8_t v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v___x_4352_ = lean_box(1);
v___x_4353_ = 0;
v___x_4354_ = 1;
v___x_4355_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4356_ = lean_unsigned_to_nat(0u);
v___x_4357_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_4358_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4359_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_4360_ = lean_box(0);
lean_inc(v___x_4346_);
v___x_4361_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4361_, 0, v___x_4355_);
lean_ctor_set(v___x_4361_, 1, v___x_4346_);
lean_ctor_set(v___x_4361_, 2, v___x_4358_);
lean_ctor_set(v___x_4361_, 3, v___x_4359_);
lean_ctor_set(v___x_4361_, 4, v___x_4360_);
lean_ctor_set(v___x_4361_, 5, v___x_4356_);
lean_ctor_set(v___x_4361_, 6, v___x_4360_);
lean_ctor_set_uint8(v___x_4361_, sizeof(void*)*7, v___x_4353_);
lean_ctor_set_uint8(v___x_4361_, sizeof(void*)*7 + 1, v___x_4353_);
lean_ctor_set_uint8(v___x_4361_, sizeof(void*)*7 + 2, v___x_4353_);
lean_ctor_set_uint8(v___x_4361_, sizeof(void*)*7 + 3, v___x_4354_);
v___x_4362_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4363_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4364_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4365_, 0, v___x_4362_);
lean_ctor_set(v___x_4365_, 1, v___x_4363_);
lean_ctor_set(v___x_4365_, 2, v___x_4346_);
lean_ctor_set(v___x_4365_, 3, v___x_4357_);
lean_ctor_set(v___x_4365_, 4, v___x_4364_);
v___x_4366_ = lean_st_mk_ref(v___x_4365_);
v___x_4367_ = l_Lean_Linter_checkDeprecatedAt(v_ref_4347_, v_declName_4348_, v___x_4352_, v___x_4361_, v___x_4366_, v___y_4349_, v___y_4350_);
lean_dec_ref_known(v___x_4361_, 7);
if (lean_obj_tag(v___x_4367_) == 0)
{
lean_object* v_a_4368_; lean_object* v___x_4370_; uint8_t v_isShared_4371_; uint8_t v_isSharedCheck_4376_; 
v_a_4368_ = lean_ctor_get(v___x_4367_, 0);
v_isSharedCheck_4376_ = !lean_is_exclusive(v___x_4367_);
if (v_isSharedCheck_4376_ == 0)
{
v___x_4370_ = v___x_4367_;
v_isShared_4371_ = v_isSharedCheck_4376_;
goto v_resetjp_4369_;
}
else
{
lean_inc(v_a_4368_);
lean_dec(v___x_4367_);
v___x_4370_ = lean_box(0);
v_isShared_4371_ = v_isSharedCheck_4376_;
goto v_resetjp_4369_;
}
v_resetjp_4369_:
{
lean_object* v___x_4372_; lean_object* v___x_4374_; 
v___x_4372_ = lean_st_ref_get(v___x_4366_);
lean_dec(v___x_4366_);
lean_dec(v___x_4372_);
if (v_isShared_4371_ == 0)
{
v___x_4374_ = v___x_4370_;
goto v_reusejp_4373_;
}
else
{
lean_object* v_reuseFailAlloc_4375_; 
v_reuseFailAlloc_4375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4375_, 0, v_a_4368_);
v___x_4374_ = v_reuseFailAlloc_4375_;
goto v_reusejp_4373_;
}
v_reusejp_4373_:
{
return v___x_4374_;
}
}
}
else
{
lean_dec(v___x_4366_);
return v___x_4367_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v___x_4377_, lean_object* v_ref_4378_, lean_object* v_declName_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_){
_start:
{
lean_object* v_res_4383_; 
v_res_4383_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(v___x_4377_, v_ref_4378_, v_declName_4379_, v___y_4380_, v___y_4381_);
lean_dec(v___y_4381_);
lean_dec_ref(v___y_4380_);
lean_dec(v_ref_4378_);
return v_res_4383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; 
v___f_4387_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4388_ = l_Lean_Core_checkDeprecatedAtRef;
v___x_4389_ = lean_box(0);
v___x_4390_ = lean_st_ref_swap(v___x_4388_, v___f_4387_);
lean_dec(v___x_4390_);
v___x_4391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4391_, 0, v___x_4389_);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v_a_4392_){
_start:
{
lean_object* v_res_4393_; 
v_res_4393_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
return v_res_4393_;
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
