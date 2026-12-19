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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lean_Syntax_instInhabitedRange_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_shouldCheckDeprecated___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_go(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__0;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__26(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3;
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__0_value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___closed__0_value)} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__1 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__29(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__29___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___boxed(lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "The `+typeChanged` marker is not needed because the updated constant has the same type."};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "This warning can be disabled with `set_option "};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "` is itself deprecated, but without an explicit replacement; `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "` is being deprecated in favor of a deprecated declaration"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "` is itself deprecated in favor of `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "`; consider deprecating `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` in favor of `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` instead"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Deprecate in favor of `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` instead:"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Invalid `[deprecated]` attribute: `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "` cannot be deprecated in favor of itself"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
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
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l_Lean_Linter_checkDeprecated___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0_value)}};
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
static const lean_ctor_object l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0_value)}};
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
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object* v_opts_362_, lean_object* v_opt_363_){
_start:
{
lean_object* v_name_364_; lean_object* v_defValue_365_; lean_object* v_map_366_; lean_object* v___x_367_; 
v_name_364_ = lean_ctor_get(v_opt_363_, 0);
v_defValue_365_ = lean_ctor_get(v_opt_363_, 1);
v_map_366_ = lean_ctor_get(v_opts_362_, 0);
v___x_367_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_366_, v_name_364_);
if (lean_obj_tag(v___x_367_) == 0)
{
uint8_t v___x_368_; 
v___x_368_ = lean_unbox(v_defValue_365_);
return v___x_368_;
}
else
{
lean_object* v_val_369_; 
v_val_369_ = lean_ctor_get(v___x_367_, 0);
lean_inc(v_val_369_);
lean_dec_ref_known(v___x_367_, 1);
if (lean_obj_tag(v_val_369_) == 1)
{
uint8_t v_v_370_; 
v_v_370_ = lean_ctor_get_uint8(v_val_369_, 0);
lean_dec_ref_known(v_val_369_, 0);
return v_v_370_;
}
else
{
uint8_t v___x_371_; 
lean_dec(v_val_369_);
v___x_371_ = lean_unbox(v_defValue_365_);
return v___x_371_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object* v_opts_372_, lean_object* v_opt_373_){
_start:
{
uint8_t v_res_374_; lean_object* v_r_375_; 
v_res_374_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v_opts_372_, v_opt_373_);
lean_dec_ref(v_opt_373_);
lean_dec_ref(v_opts_372_);
v_r_375_ = lean_box(v_res_374_);
return v_r_375_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object* v_x_376_, lean_object* v_x_377_){
_start:
{
if (lean_obj_tag(v_x_376_) == 0)
{
if (lean_obj_tag(v_x_377_) == 0)
{
uint8_t v___x_378_; 
v___x_378_ = 1;
return v___x_378_;
}
else
{
uint8_t v___x_379_; 
v___x_379_ = 0;
return v___x_379_;
}
}
else
{
if (lean_obj_tag(v_x_377_) == 0)
{
uint8_t v___x_380_; 
v___x_380_ = 0;
return v___x_380_;
}
else
{
lean_object* v_val_381_; lean_object* v_val_382_; uint8_t v___x_383_; 
v_val_381_ = lean_ctor_get(v_x_376_, 0);
v_val_382_ = lean_ctor_get(v_x_377_, 0);
v___x_383_ = lean_name_eq(v_val_381_, v_val_382_);
return v___x_383_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object* v_x_384_, lean_object* v_x_385_){
_start:
{
uint8_t v_res_386_; lean_object* v_r_387_; 
v_res_386_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_x_384_, v_x_385_);
lean_dec(v_x_385_);
lean_dec(v_x_384_);
v_r_387_ = lean_box(v_res_386_);
return v_r_387_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_env_388_, lean_object* v_n_389_, lean_object* v_x_390_){
_start:
{
uint8_t v___x_391_; uint8_t v___x_392_; 
v___x_391_ = 1;
v___x_392_ = l_Lean_Environment_contains(v_env_388_, v_n_389_, v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_env_393_, lean_object* v_n_394_, lean_object* v_x_395_){
_start:
{
uint8_t v_res_396_; lean_object* v_r_397_; 
v_res_396_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_env_393_, v_n_394_, v_x_395_);
lean_dec_ref(v_x_395_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_x_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_x_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_x_401_);
lean_dec_ref(v_x_401_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_x_403_, lean_object* v_x_404_, lean_object* v_x_405_, lean_object* v___y_406_){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_box(0);
v___x_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_x_410_, lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_x_410_, v_x_411_, v_x_412_, v___y_413_);
lean_dec(v___y_413_);
lean_dec_ref(v_x_412_);
lean_dec_ref(v_x_411_);
lean_dec(v_x_410_);
return v_res_415_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_416_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_418_, 0, v___x_417_);
return v___x_418_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_419_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_420_ = lean_unsigned_to_nat(0u);
v___x_421_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
lean_ctor_set(v___x_421_, 1, v___x_420_);
lean_ctor_set(v___x_421_, 2, v___x_420_);
lean_ctor_set(v___x_421_, 3, v___x_420_);
lean_ctor_set(v___x_421_, 4, v___x_419_);
lean_ctor_set(v___x_421_, 5, v___x_419_);
lean_ctor_set(v___x_421_, 6, v___x_419_);
lean_ctor_set(v___x_421_, 7, v___x_419_);
lean_ctor_set(v___x_421_, 8, v___x_419_);
lean_ctor_set(v___x_421_, 9, v___x_419_);
lean_ctor_set(v___x_421_, 10, v___x_419_);
return v___x_421_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_422_ = lean_unsigned_to_nat(32u);
v___x_423_ = lean_mk_empty_array_with_capacity(v___x_422_);
v___x_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
return v___x_424_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_425_ = ((size_t)5ULL);
v___x_426_ = lean_unsigned_to_nat(0u);
v___x_427_ = lean_unsigned_to_nat(32u);
v___x_428_ = lean_mk_empty_array_with_capacity(v___x_427_);
v___x_429_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_430_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
lean_ctor_set(v___x_430_, 2, v___x_426_);
lean_ctor_set(v___x_430_, 3, v___x_426_);
lean_ctor_set_usize(v___x_430_, 4, v___x_425_);
return v___x_430_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_431_ = lean_box(1);
v___x_432_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_433_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_434_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_434_, 0, v___x_433_);
lean_ctor_set(v___x_434_, 1, v___x_432_);
lean_ctor_set(v___x_434_, 2, v___x_431_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
lean_object* v___x_439_; lean_object* v_toCold_440_; lean_object* v_env_441_; lean_object* v_options_442_; uint8_t v___x_443_; lean_object* v_env_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_439_ = lean_st_ref_get(v___y_437_);
v_toCold_440_ = lean_ctor_get(v___y_436_, 0);
v_env_441_ = lean_ctor_get(v___x_439_, 0);
lean_inc_ref(v_env_441_);
lean_dec(v___x_439_);
v_options_442_ = lean_ctor_get(v_toCold_440_, 2);
v___x_443_ = 0;
v_env_444_ = l_Lean_Environment_setRecordingDeps(v_env_441_, v___x_443_);
v___x_445_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_446_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__5);
lean_inc_ref(v_options_442_);
v___x_447_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_447_, 0, v_env_444_);
lean_ctor_set(v___x_447_, 1, v___x_445_);
lean_ctor_set(v___x_447_, 2, v___x_446_);
lean_ctor_set(v___x_447_, 3, v_options_442_);
v___x_448_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
lean_ctor_set(v___x_448_, 1, v_msgData_435_);
v___x_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msgData_450_, v___y_451_, v___y_452_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
return v_res_454_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0(uint8_t v_suppressElabErrors_463_, lean_object* v_x_464_){
_start:
{
if (lean_obj_tag(v_x_464_) == 1)
{
lean_object* v_pre_465_; 
v_pre_465_ = lean_ctor_get(v_x_464_, 0);
switch(lean_obj_tag(v_pre_465_))
{
case 1:
{
lean_object* v_pre_466_; 
v_pre_466_ = lean_ctor_get(v_pre_465_, 0);
switch(lean_obj_tag(v_pre_466_))
{
case 0:
{
lean_object* v_str_467_; lean_object* v_str_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v_str_467_ = lean_ctor_get(v_x_464_, 1);
v_str_468_ = lean_ctor_get(v_pre_465_, 1);
v___x_469_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__0));
v___x_470_ = lean_string_dec_eq(v_str_468_, v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__1));
v___x_472_ = lean_string_dec_eq(v_str_468_, v___x_471_);
if (v___x_472_ == 0)
{
return v___x_472_;
}
else
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__2));
v___x_474_ = lean_string_dec_eq(v_str_467_, v___x_473_);
if (v___x_474_ == 0)
{
return v___x_474_;
}
else
{
return v_suppressElabErrors_463_;
}
}
}
else
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__3));
v___x_476_ = lean_string_dec_eq(v_str_467_, v___x_475_);
if (v___x_476_ == 0)
{
return v___x_476_;
}
else
{
return v_suppressElabErrors_463_;
}
}
}
case 1:
{
lean_object* v_pre_477_; 
v_pre_477_ = lean_ctor_get(v_pre_466_, 0);
if (lean_obj_tag(v_pre_477_) == 0)
{
lean_object* v_str_478_; lean_object* v_str_479_; lean_object* v_str_480_; lean_object* v___x_481_; uint8_t v___x_482_; 
v_str_478_ = lean_ctor_get(v_x_464_, 1);
v_str_479_ = lean_ctor_get(v_pre_465_, 1);
v_str_480_ = lean_ctor_get(v_pre_466_, 1);
v___x_481_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__4));
v___x_482_ = lean_string_dec_eq(v_str_480_, v___x_481_);
if (v___x_482_ == 0)
{
return v___x_482_;
}
else
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__5));
v___x_484_ = lean_string_dec_eq(v_str_479_, v___x_483_);
if (v___x_484_ == 0)
{
return v___x_484_;
}
else
{
lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_485_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__6));
v___x_486_ = lean_string_dec_eq(v_str_478_, v___x_485_);
if (v___x_486_ == 0)
{
return v___x_486_;
}
else
{
return v_suppressElabErrors_463_;
}
}
}
}
else
{
uint8_t v___x_487_; 
v___x_487_ = 0;
return v___x_487_;
}
}
default: 
{
uint8_t v___x_488_; 
v___x_488_ = 0;
return v___x_488_;
}
}
}
case 0:
{
lean_object* v_str_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_str_489_ = lean_ctor_get(v_x_464_, 1);
v___x_490_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___closed__7));
v___x_491_ = lean_string_dec_eq(v_str_489_, v___x_490_);
if (v___x_491_ == 0)
{
return v___x_491_;
}
else
{
return v_suppressElabErrors_463_;
}
}
default: 
{
uint8_t v___x_492_; 
v___x_492_ = 0;
return v___x_492_;
}
}
}
else
{
uint8_t v___x_493_; 
v___x_493_ = 0;
return v___x_493_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___boxed(lean_object* v_suppressElabErrors_494_, lean_object* v_x_495_){
_start:
{
uint8_t v_suppressElabErrors_boxed_496_; uint8_t v_res_497_; lean_object* v_r_498_; 
v_suppressElabErrors_boxed_496_ = lean_unbox(v_suppressElabErrors_494_);
v_res_497_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0(v_suppressElabErrors_boxed_496_, v_x_495_);
lean_dec(v_x_495_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5(lean_object* v_ref_500_, lean_object* v_msgData_501_, uint8_t v_severity_502_, uint8_t v_isSilent_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
lean_object* v___y_508_; uint8_t v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; uint8_t v___y_513_; lean_object* v___y_514_; lean_object* v_toCold_515_; lean_object* v___y_516_; lean_object* v___y_545_; lean_object* v___y_546_; uint8_t v___y_547_; uint8_t v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; uint8_t v___y_551_; lean_object* v___y_552_; uint8_t v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; uint8_t v___y_575_; lean_object* v___y_576_; uint8_t v___y_577_; lean_object* v___y_578_; uint8_t v___y_582_; uint8_t v___y_583_; uint8_t v___x_593_; uint8_t v___y_595_; uint8_t v___x_601_; 
v___x_593_ = 2;
v___x_601_ = l_Lean_instBEqMessageSeverity_beq(v_severity_502_, v___x_593_);
if (v___x_601_ == 0)
{
v___y_595_ = v___x_601_;
goto v___jp_594_;
}
else
{
uint8_t v___x_602_; 
lean_inc_ref(v_msgData_501_);
v___x_602_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_501_);
if (v___x_602_ == 0)
{
v___y_595_ = v___x_602_;
goto v___jp_594_;
}
else
{
lean_object* v___x_603_; lean_object* v___x_604_; 
lean_dec_ref(v_msgData_501_);
v___x_603_ = lean_box(0);
v___x_604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_604_, 0, v___x_603_);
return v___x_604_;
}
}
v___jp_507_:
{
lean_object* v_currNamespace_517_; lean_object* v_openDecls_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v_env_523_; lean_object* v_nextMacroScope_524_; lean_object* v_ngen_525_; lean_object* v_auxDeclNGen_526_; lean_object* v_traceState_527_; lean_object* v_cache_528_; lean_object* v_recordedDeps_529_; lean_object* v_messages_530_; lean_object* v_infoState_531_; lean_object* v_snapshotTasks_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_543_; 
v_currNamespace_517_ = lean_ctor_get(v_toCold_515_, 4);
v_openDecls_518_ = lean_ctor_get(v_toCold_515_, 5);
lean_inc(v_openDecls_518_);
lean_inc(v_currNamespace_517_);
v___x_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_519_, 0, v_currNamespace_517_);
lean_ctor_set(v___x_519_, 1, v_openDecls_518_);
v___x_520_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v___y_514_);
lean_inc_ref(v___y_511_);
lean_inc_ref(v___y_508_);
v___x_521_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_521_, 0, v___y_508_);
lean_ctor_set(v___x_521_, 1, v___y_510_);
lean_ctor_set(v___x_521_, 2, v___y_512_);
lean_ctor_set(v___x_521_, 3, v___y_511_);
lean_ctor_set(v___x_521_, 4, v___x_520_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*5, v___y_509_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*5 + 1, v___y_513_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*5 + 2, v_isSilent_503_);
v___x_522_ = lean_st_ref_take(v___y_516_);
v_env_523_ = lean_ctor_get(v___x_522_, 0);
v_nextMacroScope_524_ = lean_ctor_get(v___x_522_, 1);
v_ngen_525_ = lean_ctor_get(v___x_522_, 2);
v_auxDeclNGen_526_ = lean_ctor_get(v___x_522_, 3);
v_traceState_527_ = lean_ctor_get(v___x_522_, 4);
v_cache_528_ = lean_ctor_get(v___x_522_, 5);
v_recordedDeps_529_ = lean_ctor_get(v___x_522_, 6);
v_messages_530_ = lean_ctor_get(v___x_522_, 7);
v_infoState_531_ = lean_ctor_get(v___x_522_, 8);
v_snapshotTasks_532_ = lean_ctor_get(v___x_522_, 9);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_522_);
if (v_isSharedCheck_543_ == 0)
{
v___x_534_ = v___x_522_;
v_isShared_535_ = v_isSharedCheck_543_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_snapshotTasks_532_);
lean_inc(v_infoState_531_);
lean_inc(v_messages_530_);
lean_inc(v_recordedDeps_529_);
lean_inc(v_cache_528_);
lean_inc(v_traceState_527_);
lean_inc(v_auxDeclNGen_526_);
lean_inc(v_ngen_525_);
lean_inc(v_nextMacroScope_524_);
lean_inc(v_env_523_);
lean_dec(v___x_522_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_543_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_536_ = lean_box(0);
v___x_537_ = l_Lean_MessageLog_add(v___x_521_, v_messages_530_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 7, v___x_537_);
v___x_539_ = v___x_534_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_env_523_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_nextMacroScope_524_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_ngen_525_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v_auxDeclNGen_526_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v_traceState_527_);
lean_ctor_set(v_reuseFailAlloc_542_, 5, v_cache_528_);
lean_ctor_set(v_reuseFailAlloc_542_, 6, v_recordedDeps_529_);
lean_ctor_set(v_reuseFailAlloc_542_, 7, v___x_537_);
lean_ctor_set(v_reuseFailAlloc_542_, 8, v_infoState_531_);
lean_ctor_set(v_reuseFailAlloc_542_, 9, v_snapshotTasks_532_);
v___x_539_ = v_reuseFailAlloc_542_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = lean_st_ref_put(v___y_516_, v___x_539_);
v___x_541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_541_, 0, v___x_536_);
return v___x_541_;
}
}
}
v___jp_544_:
{
lean_object* v_fileName_553_; lean_object* v_fileMap_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v_a_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_570_; 
v_fileName_553_ = lean_ctor_get(v___y_549_, 0);
v_fileMap_554_ = lean_ctor_get(v___y_549_, 1);
v___x_555_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_501_);
v___x_556_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v___x_555_, v___y_504_, v___y_505_);
v_a_557_ = lean_ctor_get(v___x_556_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_556_);
if (v_isSharedCheck_570_ == 0)
{
v___x_559_ = v___x_556_;
v_isShared_560_ = v_isSharedCheck_570_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_a_557_);
lean_dec(v___x_556_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_570_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
lean_inc_ref_n(v_fileMap_554_, 2);
v___x_561_ = l_Lean_FileMap_toPosition(v_fileMap_554_, v___y_550_);
lean_dec(v___y_550_);
v___x_562_ = l_Lean_FileMap_toPosition(v_fileMap_554_, v___y_552_);
lean_dec(v___y_552_);
v___x_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
v___x_564_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0));
if (v___y_547_ == 0)
{
lean_del_object(v___x_559_);
lean_dec_ref(v___y_546_);
v___y_508_ = v_fileName_553_;
v___y_509_ = v___y_548_;
v___y_510_ = v___x_561_;
v___y_511_ = v___x_564_;
v___y_512_ = v___x_563_;
v___y_513_ = v___y_551_;
v___y_514_ = v_a_557_;
v_toCold_515_ = v___y_545_;
v___y_516_ = v___y_505_;
goto v___jp_507_;
}
else
{
uint8_t v___x_565_; 
lean_inc(v_a_557_);
v___x_565_ = l_Lean_MessageData_hasTag(v___y_546_, v_a_557_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_568_; 
lean_dec_ref_known(v___x_563_, 1);
lean_dec_ref(v___x_561_);
lean_dec(v_a_557_);
v___x_566_ = lean_box(0);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 0, v___x_566_);
v___x_568_ = v___x_559_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
else
{
lean_del_object(v___x_559_);
v___y_508_ = v_fileName_553_;
v___y_509_ = v___y_548_;
v___y_510_ = v___x_561_;
v___y_511_ = v___x_564_;
v___y_512_ = v___x_563_;
v___y_513_ = v___y_551_;
v___y_514_ = v_a_557_;
v_toCold_515_ = v___y_545_;
v___y_516_ = v___y_505_;
goto v___jp_507_;
}
}
}
}
v___jp_571_:
{
lean_object* v___x_579_; 
v___x_579_ = l_Lean_Syntax_getTailPos_x3f(v___y_576_, v___y_575_);
lean_dec(v___y_576_);
if (lean_obj_tag(v___x_579_) == 0)
{
lean_inc(v___y_578_);
v___y_545_ = v___y_573_;
v___y_546_ = v___y_574_;
v___y_547_ = v___y_572_;
v___y_548_ = v___y_575_;
v___y_549_ = v___y_573_;
v___y_550_ = v___y_578_;
v___y_551_ = v___y_577_;
v___y_552_ = v___y_578_;
goto v___jp_544_;
}
else
{
lean_object* v_val_580_; 
v_val_580_ = lean_ctor_get(v___x_579_, 0);
lean_inc(v_val_580_);
lean_dec_ref_known(v___x_579_, 1);
v___y_545_ = v___y_573_;
v___y_546_ = v___y_574_;
v___y_547_ = v___y_572_;
v___y_548_ = v___y_575_;
v___y_549_ = v___y_573_;
v___y_550_ = v___y_578_;
v___y_551_ = v___y_577_;
v___y_552_ = v_val_580_;
goto v___jp_544_;
}
}
v___jp_581_:
{
lean_object* v_toCold_584_; lean_object* v_ref_585_; uint8_t v_suppressElabErrors_586_; lean_object* v___x_587_; lean_object* v___f_588_; lean_object* v_ref_589_; lean_object* v___x_590_; 
v_toCold_584_ = lean_ctor_get(v___y_504_, 0);
v_ref_585_ = lean_ctor_get(v___y_504_, 2);
v_suppressElabErrors_586_ = lean_ctor_get_uint8(v___y_504_, sizeof(void*)*3 + 2);
v___x_587_ = lean_box(v_suppressElabErrors_586_);
v___f_588_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___boxed), 2, 1);
lean_closure_set(v___f_588_, 0, v___x_587_);
v_ref_589_ = l_Lean_replaceRef(v_ref_500_, v_ref_585_);
v___x_590_ = l_Lean_Syntax_getPos_x3f(v_ref_589_, v___y_582_);
if (lean_obj_tag(v___x_590_) == 0)
{
lean_object* v___x_591_; 
v___x_591_ = lean_unsigned_to_nat(0u);
v___y_572_ = v_suppressElabErrors_586_;
v___y_573_ = v_toCold_584_;
v___y_574_ = v___f_588_;
v___y_575_ = v___y_582_;
v___y_576_ = v_ref_589_;
v___y_577_ = v___y_583_;
v___y_578_ = v___x_591_;
goto v___jp_571_;
}
else
{
lean_object* v_val_592_; 
v_val_592_ = lean_ctor_get(v___x_590_, 0);
lean_inc(v_val_592_);
lean_dec_ref_known(v___x_590_, 1);
v___y_572_ = v_suppressElabErrors_586_;
v___y_573_ = v_toCold_584_;
v___y_574_ = v___f_588_;
v___y_575_ = v___y_582_;
v___y_576_ = v_ref_589_;
v___y_577_ = v___y_583_;
v___y_578_ = v_val_592_;
goto v___jp_571_;
}
}
v___jp_594_:
{
uint8_t v___x_596_; uint8_t v___x_597_; 
v___x_596_ = 1;
v___x_597_ = l_Lean_instBEqMessageSeverity_beq(v_severity_502_, v___x_596_);
if (v___x_597_ == 0)
{
v___y_582_ = v___y_595_;
v___y_583_ = v_severity_502_;
goto v___jp_581_;
}
else
{
lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_598_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_504_);
v___x_599_ = l_Lean_warningAsError;
v___x_600_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_598_, v___x_599_);
lean_dec_ref(v___x_598_);
if (v___x_600_ == 0)
{
v___y_582_ = v___y_595_;
v___y_583_ = v_severity_502_;
goto v___jp_581_;
}
else
{
v___y_582_ = v___y_595_;
v___y_583_ = v___x_593_;
goto v___jp_581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___boxed(lean_object* v_ref_605_, lean_object* v_msgData_606_, lean_object* v_severity_607_, lean_object* v_isSilent_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
uint8_t v_severity_boxed_612_; uint8_t v_isSilent_boxed_613_; lean_object* v_res_614_; 
v_severity_boxed_612_ = lean_unbox(v_severity_607_);
v_isSilent_boxed_613_ = lean_unbox(v_isSilent_608_);
v_res_614_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5(v_ref_605_, v_msgData_606_, v_severity_boxed_612_, v_isSilent_boxed_613_, v___y_609_, v___y_610_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v_ref_605_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_msgData_615_, uint8_t v_severity_616_, uint8_t v_isSilent_617_, lean_object* v___y_618_, lean_object* v___y_619_){
_start:
{
lean_object* v_ref_621_; lean_object* v___x_622_; 
v_ref_621_ = lean_ctor_get(v___y_618_, 2);
v___x_622_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5(v_ref_621_, v_msgData_615_, v_severity_616_, v_isSilent_617_, v___y_618_, v___y_619_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_msgData_623_, lean_object* v_severity_624_, lean_object* v_isSilent_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
uint8_t v_severity_boxed_629_; uint8_t v_isSilent_boxed_630_; lean_object* v_res_631_; 
v_severity_boxed_629_ = lean_unbox(v_severity_624_);
v_isSilent_boxed_630_ = lean_unbox(v_isSilent_625_);
v_res_631_ = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(v_msgData_623_, v_severity_boxed_629_, v_isSilent_boxed_630_, v___y_626_, v___y_627_);
lean_dec(v___y_627_);
lean_dec_ref(v___y_626_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(lean_object* v_msgData_632_, lean_object* v___y_633_, lean_object* v___y_634_){
_start:
{
uint8_t v___x_636_; uint8_t v___x_637_; lean_object* v___x_638_; 
v___x_636_ = 1;
v___x_637_ = 0;
v___x_638_ = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(v_msgData_632_, v___x_636_, v___x_637_, v___y_633_, v___y_634_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1___boxed(lean_object* v_msgData_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msgData_639_, v___y_640_, v___y_641_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
return v_res_643_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg(lean_object* v_keys_644_, lean_object* v_i_645_, lean_object* v_k_646_){
_start:
{
lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = lean_array_get_size(v_keys_644_);
v___x_648_ = lean_nat_dec_lt(v_i_645_, v___x_647_);
if (v___x_648_ == 0)
{
lean_dec(v_i_645_);
return v___x_648_;
}
else
{
lean_object* v_k_x27_649_; uint8_t v___x_650_; 
v_k_x27_649_ = lean_array_fget_borrowed(v_keys_644_, v_i_645_);
v___x_650_ = l_Lean_instBEqExtraModUse_beq(v_k_646_, v_k_x27_649_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_unsigned_to_nat(1u);
v___x_652_ = lean_nat_add(v_i_645_, v___x_651_);
lean_dec(v_i_645_);
v_i_645_ = v___x_652_;
goto _start;
}
else
{
lean_dec(v_i_645_);
return v___x_648_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg___boxed(lean_object* v_keys_654_, lean_object* v_i_655_, lean_object* v_k_656_){
_start:
{
uint8_t v_res_657_; lean_object* v_r_658_; 
v_res_657_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg(v_keys_654_, v_i_655_, v_k_656_);
lean_dec_ref(v_k_656_);
lean_dec_ref(v_keys_654_);
v_r_658_ = lean_box(v_res_657_);
return v_r_658_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg(lean_object* v_x_659_, size_t v_x_660_, lean_object* v_x_661_){
_start:
{
if (lean_obj_tag(v_x_659_) == 0)
{
lean_object* v_es_662_; lean_object* v___x_663_; size_t v___x_664_; size_t v___x_665_; lean_object* v_j_666_; lean_object* v___x_667_; 
v_es_662_ = lean_ctor_get(v_x_659_, 0);
v___x_663_ = lean_box(2);
v___x_664_ = ((size_t)31ULL);
v___x_665_ = lean_usize_land(v_x_660_, v___x_664_);
v_j_666_ = lean_usize_to_nat(v___x_665_);
v___x_667_ = lean_array_get_borrowed(v___x_663_, v_es_662_, v_j_666_);
lean_dec(v_j_666_);
switch(lean_obj_tag(v___x_667_))
{
case 0:
{
lean_object* v_key_668_; uint8_t v___x_669_; 
v_key_668_ = lean_ctor_get(v___x_667_, 0);
v___x_669_ = l_Lean_instBEqExtraModUse_beq(v_x_661_, v_key_668_);
return v___x_669_;
}
case 1:
{
lean_object* v_node_670_; size_t v___x_671_; size_t v___x_672_; 
v_node_670_ = lean_ctor_get(v___x_667_, 0);
v___x_671_ = ((size_t)5ULL);
v___x_672_ = lean_usize_shift_right(v_x_660_, v___x_671_);
v_x_659_ = v_node_670_;
v_x_660_ = v___x_672_;
goto _start;
}
default: 
{
uint8_t v___x_674_; 
v___x_674_ = 0;
return v___x_674_;
}
}
}
else
{
lean_object* v_ks_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v_ks_675_ = lean_ctor_get(v_x_659_, 0);
v___x_676_ = lean_unsigned_to_nat(0u);
v___x_677_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg(v_ks_675_, v___x_676_, v_x_661_);
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg___boxed(lean_object* v_x_678_, lean_object* v_x_679_, lean_object* v_x_680_){
_start:
{
size_t v_x_45449__boxed_681_; uint8_t v_res_682_; lean_object* v_r_683_; 
v_x_45449__boxed_681_ = lean_unbox_usize(v_x_679_);
lean_dec(v_x_679_);
v_res_682_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg(v_x_678_, v_x_45449__boxed_681_, v_x_680_);
lean_dec_ref(v_x_680_);
lean_dec_ref(v_x_678_);
v_r_683_ = lean_box(v_res_682_);
return v_r_683_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg(lean_object* v_x_684_, lean_object* v_x_685_){
_start:
{
uint64_t v___x_686_; size_t v___x_687_; uint8_t v___x_688_; 
v___x_686_ = l_Lean_instHashableExtraModUse_hash(v_x_685_);
v___x_687_ = lean_uint64_to_usize(v___x_686_);
v___x_688_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg(v_x_684_, v___x_687_, v_x_685_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
uint8_t v_res_691_; lean_object* v_r_692_; 
v_res_691_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg(v_x_689_, v_x_690_);
lean_dec_ref(v_x_690_);
lean_dec_ref(v_x_689_);
v_r_692_ = lean_box(v_res_691_);
return v_r_692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object* v___x_693_, lean_object* v_entry_694_, lean_object* v_s_695_){
_start:
{
lean_object* v_addEntryFn_696_; lean_object* v_importedEntries_697_; lean_object* v_state_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_706_; 
v_addEntryFn_696_ = lean_ctor_get(v___x_693_, 3);
lean_inc(v_addEntryFn_696_);
lean_dec_ref(v___x_693_);
v_importedEntries_697_ = lean_ctor_get(v_s_695_, 0);
v_state_698_ = lean_ctor_get(v_s_695_, 1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_s_695_);
if (v_isSharedCheck_706_ == 0)
{
v___x_700_ = v_s_695_;
v_isShared_701_ = v_isSharedCheck_706_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_state_698_);
lean_inc(v_importedEntries_697_);
lean_dec(v_s_695_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_706_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v_state_702_; lean_object* v___x_704_; 
v_state_702_ = lean_apply_2(v_addEntryFn_696_, v_state_698_, v_entry_694_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 1, v_state_702_);
v___x_704_ = v___x_700_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_importedEntries_697_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_state_702_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__0(void){
_start:
{
lean_object* v___x_707_; double v___x_708_; 
v___x_707_ = lean_unsigned_to_nat(0u);
v___x_708_ = lean_float_of_nat(v___x_707_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object* v_cls_711_, lean_object* v_msg_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
lean_object* v_ref_716_; lean_object* v___x_717_; lean_object* v_a_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_763_; 
v_ref_716_ = lean_ctor_get(v___y_713_, 2);
v___x_717_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_712_, v___y_713_, v___y_714_);
v_a_718_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_763_ == 0)
{
v___x_720_ = v___x_717_;
v_isShared_721_ = v_isSharedCheck_763_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_a_718_);
lean_dec(v___x_717_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_763_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_722_; lean_object* v_traceState_723_; lean_object* v_env_724_; lean_object* v_nextMacroScope_725_; lean_object* v_ngen_726_; lean_object* v_auxDeclNGen_727_; lean_object* v_cache_728_; lean_object* v_recordedDeps_729_; lean_object* v_messages_730_; lean_object* v_infoState_731_; lean_object* v_snapshotTasks_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_762_; 
v___x_722_ = lean_st_ref_take(v___y_714_);
v_traceState_723_ = lean_ctor_get(v___x_722_, 4);
v_env_724_ = lean_ctor_get(v___x_722_, 0);
v_nextMacroScope_725_ = lean_ctor_get(v___x_722_, 1);
v_ngen_726_ = lean_ctor_get(v___x_722_, 2);
v_auxDeclNGen_727_ = lean_ctor_get(v___x_722_, 3);
v_cache_728_ = lean_ctor_get(v___x_722_, 5);
v_recordedDeps_729_ = lean_ctor_get(v___x_722_, 6);
v_messages_730_ = lean_ctor_get(v___x_722_, 7);
v_infoState_731_ = lean_ctor_get(v___x_722_, 8);
v_snapshotTasks_732_ = lean_ctor_get(v___x_722_, 9);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_762_ == 0)
{
v___x_734_ = v___x_722_;
v_isShared_735_ = v_isSharedCheck_762_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_snapshotTasks_732_);
lean_inc(v_infoState_731_);
lean_inc(v_messages_730_);
lean_inc(v_recordedDeps_729_);
lean_inc(v_cache_728_);
lean_inc(v_traceState_723_);
lean_inc(v_auxDeclNGen_727_);
lean_inc(v_ngen_726_);
lean_inc(v_nextMacroScope_725_);
lean_inc(v_env_724_);
lean_dec(v___x_722_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_762_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
uint64_t v_tid_736_; lean_object* v_traces_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_761_; 
v_tid_736_ = lean_ctor_get_uint64(v_traceState_723_, sizeof(void*)*1);
v_traces_737_ = lean_ctor_get(v_traceState_723_, 0);
v_isSharedCheck_761_ = !lean_is_exclusive(v_traceState_723_);
if (v_isSharedCheck_761_ == 0)
{
v___x_739_ = v_traceState_723_;
v_isShared_740_ = v_isSharedCheck_761_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_traces_737_);
lean_dec(v_traceState_723_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_761_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
lean_object* v___x_741_; lean_object* v___x_742_; double v___x_743_; uint8_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_752_; 
v___x_741_ = lean_box(0);
v___x_742_ = lean_box(0);
v___x_743_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__0, &l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__0);
v___x_744_ = 0;
v___x_745_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0));
v___x_746_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_746_, 0, v_cls_711_);
lean_ctor_set(v___x_746_, 1, v___x_742_);
lean_ctor_set(v___x_746_, 2, v___x_745_);
lean_ctor_set_float(v___x_746_, sizeof(void*)*3, v___x_743_);
lean_ctor_set_float(v___x_746_, sizeof(void*)*3 + 8, v___x_743_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*3 + 16, v___x_744_);
v___x_747_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___closed__1));
v___x_748_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_748_, 0, v___x_746_);
lean_ctor_set(v___x_748_, 1, v_a_718_);
lean_ctor_set(v___x_748_, 2, v___x_747_);
lean_inc(v_ref_716_);
v___x_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_749_, 0, v_ref_716_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
v___x_750_ = l_Lean_PersistentArray_push___redArg(v_traces_737_, v___x_749_);
if (v_isShared_740_ == 0)
{
lean_ctor_set(v___x_739_, 0, v___x_750_);
v___x_752_ = v___x_739_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_750_);
lean_ctor_set_uint64(v_reuseFailAlloc_760_, sizeof(void*)*1, v_tid_736_);
v___x_752_ = v_reuseFailAlloc_760_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_754_; 
if (v_isShared_735_ == 0)
{
lean_ctor_set(v___x_734_, 4, v___x_752_);
v___x_754_ = v___x_734_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_env_724_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_nextMacroScope_725_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_ngen_726_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v_auxDeclNGen_727_);
lean_ctor_set(v_reuseFailAlloc_759_, 4, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_759_, 5, v_cache_728_);
lean_ctor_set(v_reuseFailAlloc_759_, 6, v_recordedDeps_729_);
lean_ctor_set(v_reuseFailAlloc_759_, 7, v_messages_730_);
lean_ctor_set(v_reuseFailAlloc_759_, 8, v_infoState_731_);
lean_ctor_set(v_reuseFailAlloc_759_, 9, v_snapshotTasks_732_);
v___x_754_ = v_reuseFailAlloc_759_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
lean_object* v___x_755_; lean_object* v___x_757_; 
v___x_755_ = lean_st_ref_put(v___y_714_, v___x_754_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 0, v___x_741_);
v___x_757_ = v___x_720_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_741_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object* v_cls_764_, lean_object* v_msg_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(v_cls_764_, v_msg_765_, v___y_766_, v___y_767_);
lean_dec(v___y_767_);
lean_dec_ref(v___y_766_);
return v_res_769_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
return v___x_771_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_772_; lean_object* v___x_773_; 
v___x_772_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0);
v___x_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_773_, 0, v___x_772_);
lean_ctor_set(v___x_773_, 1, v___x_772_);
return v___x_773_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_774_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6(void){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5));
v___x_780_ = l_Lean_stringToMessageData(v___x_779_);
return v___x_780_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8(void){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_783_ = l_Lean_stringToMessageData(v___x_782_);
return v___x_783_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9(void){
_start:
{
lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_784_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0));
v___x_785_ = l_Lean_stringToMessageData(v___x_784_);
return v___x_785_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11(void){
_start:
{
lean_object* v_cls_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
v_cls_788_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4));
v___x_789_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10));
v___x_790_ = l_Lean_Name_append(v___x_789_, v_cls_788_);
return v___x_790_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13(void){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_792_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12));
v___x_793_ = l_Lean_stringToMessageData(v___x_792_);
return v___x_793_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14(void){
_start:
{
lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_794_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_795_ = l_Lean_stringToMessageData(v___x_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_mod_800_, uint8_t v_isMeta_801_, lean_object* v_hint_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v_env_824_; uint8_t v_isExporting_825_; lean_object* v_entry_826_; lean_object* v___x_827_; lean_object* v_env_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_822_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2);
v___x_823_ = lean_st_ref_get(v___y_804_);
v_env_824_ = lean_ctor_get(v___x_823_, 0);
lean_inc_ref(v_env_824_);
lean_dec(v___x_823_);
v_isExporting_825_ = lean_ctor_get_uint8(v_env_824_, sizeof(void*)*13);
lean_dec_ref(v_env_824_);
lean_inc(v_mod_800_);
v_entry_826_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_826_, 0, v_mod_800_);
lean_ctor_set_uint8(v_entry_826_, sizeof(void*)*1, v_isExporting_825_);
lean_ctor_set_uint8(v_entry_826_, sizeof(void*)*1 + 1, v_isMeta_801_);
v___x_827_ = lean_st_ref_get(v___y_804_);
v_env_828_ = lean_ctor_get(v___x_827_, 0);
lean_inc_ref(v_env_828_);
lean_dec(v___x_827_);
v___x_829_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v___x_830_ = lean_box(1);
v___x_831_ = lean_box(0);
v___x_832_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_822_, v___x_829_, v_env_828_, v___x_830_, v___x_831_);
v___x_833_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg(v___x_832_, v_entry_826_);
lean_dec(v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v_toCold_834_; lean_object* v_options_835_; lean_object* v_inheritedTraceOptions_836_; uint8_t v_hasTrace_837_; lean_object* v___f_838_; uint8_t v___x_839_; lean_object* v___y_841_; 
v_toCold_834_ = lean_ctor_get(v___y_803_, 0);
v_options_835_ = lean_ctor_get(v_toCold_834_, 2);
v_inheritedTraceOptions_836_ = lean_ctor_get(v_toCold_834_, 11);
v_hasTrace_837_ = lean_ctor_get_uint8(v_options_835_, sizeof(void*)*1);
v___f_838_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_838_, 0, v___x_829_);
lean_closure_set(v___f_838_, 1, v_entry_826_);
v___x_839_ = 1;
if (v_hasTrace_837_ == 0)
{
lean_dec(v_hint_802_);
lean_dec(v_mod_800_);
v___y_841_ = v___y_804_;
goto v___jp_840_;
}
else
{
lean_object* v_cls_859_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___x_879_; uint8_t v___x_880_; 
v_cls_859_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4));
v___x_879_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11);
v___x_880_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_836_, v_options_835_, v___x_879_);
if (v___x_880_ == 0)
{
lean_dec(v_hint_802_);
lean_dec(v_mod_800_);
v___y_841_ = v___y_804_;
goto v___jp_840_;
}
else
{
lean_object* v___x_881_; lean_object* v___y_883_; 
v___x_881_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13);
if (v_isExporting_825_ == 0)
{
lean_object* v___x_890_; 
v___x_890_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17));
v___y_883_ = v___x_890_;
goto v___jp_882_;
}
else
{
lean_object* v___x_891_; 
v___x_891_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18));
v___y_883_ = v___x_891_;
goto v___jp_882_;
}
v___jp_882_:
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
lean_inc_ref(v___y_883_);
v___x_884_ = l_Lean_stringToMessageData(v___y_883_);
v___x_885_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_885_, 0, v___x_881_);
lean_ctor_set(v___x_885_, 1, v___x_884_);
v___x_886_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14);
v___x_887_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_885_);
lean_ctor_set(v___x_887_, 1, v___x_886_);
if (v_isMeta_801_ == 0)
{
lean_object* v___x_888_; 
v___x_888_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15));
v___y_866_ = v___x_887_;
v___y_867_ = v___x_888_;
goto v___jp_865_;
}
else
{
lean_object* v___x_889_; 
v___x_889_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16));
v___y_866_ = v___x_887_;
v___y_867_ = v___x_889_;
goto v___jp_865_;
}
}
}
v___jp_860_:
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_863_, 0, v___y_861_);
lean_ctor_set(v___x_863_, 1, v___y_862_);
v___x_864_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(v_cls_859_, v___x_863_, v___y_803_, v___y_804_);
if (lean_obj_tag(v___x_864_) == 0)
{
lean_dec_ref_known(v___x_864_, 1);
v___y_841_ = v___y_804_;
goto v___jp_840_;
}
else
{
lean_dec_ref(v___f_838_);
return v___x_864_;
}
}
v___jp_865_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; uint8_t v___x_874_; 
lean_inc_ref(v___y_867_);
v___x_868_ = l_Lean_stringToMessageData(v___y_867_);
v___x_869_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_869_, 0, v___y_866_);
lean_ctor_set(v___x_869_, 1, v___x_868_);
v___x_870_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6);
v___x_871_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_871_, 0, v___x_869_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
v___x_872_ = l_Lean_MessageData_ofName(v_mod_800_);
v___x_873_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_873_, 0, v___x_871_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = l_Lean_Name_isAnonymous(v_hint_802_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_875_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8);
v___x_876_ = l_Lean_MessageData_ofName(v_hint_802_);
v___x_877_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_877_, 0, v___x_875_);
lean_ctor_set(v___x_877_, 1, v___x_876_);
v___y_861_ = v___x_873_;
v___y_862_ = v___x_877_;
goto v___jp_860_;
}
else
{
lean_object* v___x_878_; 
lean_dec(v_hint_802_);
v___x_878_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v___y_861_ = v___x_873_;
v___y_862_ = v___x_878_;
goto v___jp_860_;
}
}
}
v___jp_840_:
{
lean_object* v___x_842_; lean_object* v_toEnvExtension_843_; lean_object* v_env_844_; lean_object* v_nextMacroScope_845_; lean_object* v_ngen_846_; lean_object* v_auxDeclNGen_847_; lean_object* v_traceState_848_; lean_object* v_recordedDeps_849_; lean_object* v_messages_850_; lean_object* v_infoState_851_; lean_object* v_snapshotTasks_852_; lean_object* v_asyncMode_853_; uint8_t v_logWrites_854_; lean_object* v___x_855_; 
v___x_842_ = lean_st_ref_take(v___y_841_);
v_toEnvExtension_843_ = lean_ctor_get(v___x_829_, 0);
v_env_844_ = lean_ctor_get(v___x_842_, 0);
lean_inc_ref(v_env_844_);
v_nextMacroScope_845_ = lean_ctor_get(v___x_842_, 1);
lean_inc(v_nextMacroScope_845_);
v_ngen_846_ = lean_ctor_get(v___x_842_, 2);
lean_inc_ref(v_ngen_846_);
v_auxDeclNGen_847_ = lean_ctor_get(v___x_842_, 3);
lean_inc_ref(v_auxDeclNGen_847_);
v_traceState_848_ = lean_ctor_get(v___x_842_, 4);
lean_inc_ref(v_traceState_848_);
v_recordedDeps_849_ = lean_ctor_get(v___x_842_, 6);
lean_inc_ref(v_recordedDeps_849_);
v_messages_850_ = lean_ctor_get(v___x_842_, 7);
lean_inc_ref(v_messages_850_);
v_infoState_851_ = lean_ctor_get(v___x_842_, 8);
lean_inc_ref(v_infoState_851_);
v_snapshotTasks_852_ = lean_ctor_get(v___x_842_, 9);
lean_inc_ref(v_snapshotTasks_852_);
lean_dec(v___x_842_);
v_asyncMode_853_ = lean_ctor_get(v_toEnvExtension_843_, 2);
v_logWrites_854_ = lean_ctor_get_uint8(v_toEnvExtension_843_, sizeof(void*)*6);
v___x_855_ = lean_box(0);
if (v_logWrites_854_ == 0)
{
lean_object* v___x_856_; 
lean_inc_ref(v_toEnvExtension_843_);
v___x_856_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_843_, v_env_844_, v___f_838_, v_asyncMode_853_, v___x_831_, v___x_839_);
v___y_807_ = v_traceState_848_;
v___y_808_ = v_nextMacroScope_845_;
v___y_809_ = v___x_855_;
v___y_810_ = v_ngen_846_;
v___y_811_ = v___y_841_;
v___y_812_ = v_infoState_851_;
v___y_813_ = v_recordedDeps_849_;
v___y_814_ = v_auxDeclNGen_847_;
v___y_815_ = v_snapshotTasks_852_;
v___y_816_ = v_messages_850_;
v___y_817_ = v___x_856_;
goto v___jp_806_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; 
lean_inc_ref_n(v_toEnvExtension_843_, 2);
v___x_857_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_843_, v_env_844_);
lean_dec_ref(v_env_844_);
v___x_858_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_843_, v___x_857_, v___f_838_, v_asyncMode_853_, v___x_831_, v___x_839_);
v___y_807_ = v_traceState_848_;
v___y_808_ = v_nextMacroScope_845_;
v___y_809_ = v___x_855_;
v___y_810_ = v_ngen_846_;
v___y_811_ = v___y_841_;
v___y_812_ = v_infoState_851_;
v___y_813_ = v_recordedDeps_849_;
v___y_814_ = v_auxDeclNGen_847_;
v___y_815_ = v_snapshotTasks_852_;
v___y_816_ = v_messages_850_;
v___y_817_ = v___x_858_;
goto v___jp_806_;
}
}
}
else
{
lean_object* v___x_892_; lean_object* v___x_893_; 
lean_dec_ref_known(v_entry_826_, 1);
lean_dec(v_hint_802_);
lean_dec(v_mod_800_);
v___x_892_ = lean_box(0);
v___x_893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
return v___x_893_;
}
v___jp_806_:
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_818_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1);
v___x_819_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_819_, 0, v___y_817_);
lean_ctor_set(v___x_819_, 1, v___y_808_);
lean_ctor_set(v___x_819_, 2, v___y_810_);
lean_ctor_set(v___x_819_, 3, v___y_814_);
lean_ctor_set(v___x_819_, 4, v___y_807_);
lean_ctor_set(v___x_819_, 5, v___x_818_);
lean_ctor_set(v___x_819_, 6, v___y_813_);
lean_ctor_set(v___x_819_, 7, v___y_816_);
lean_ctor_set(v___x_819_, 8, v___y_812_);
lean_ctor_set(v___x_819_, 9, v___y_815_);
v___x_820_ = lean_st_ref_put(v___y_811_, v___x_819_);
v___x_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_821_, 0, v___y_809_);
return v___x_821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_mod_894_, lean_object* v_isMeta_895_, lean_object* v_hint_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_){
_start:
{
uint8_t v_isMeta_boxed_900_; lean_object* v_res_901_; 
v_isMeta_boxed_900_ = lean_unbox(v_isMeta_895_);
v_res_901_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_mod_894_, v_isMeta_boxed_900_, v_hint_896_, v___y_897_, v___y_898_);
lean_dec(v___y_898_);
lean_dec_ref(v___y_897_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object* v___x_902_, lean_object* v_declName_903_, lean_object* v_as_904_, size_t v_sz_905_, size_t v_i_906_, lean_object* v_b_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
uint8_t v___x_911_; 
v___x_911_ = lean_usize_dec_lt(v_i_906_, v_sz_905_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; 
lean_dec(v_declName_903_);
v___x_912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_912_, 0, v_b_907_);
return v___x_912_;
}
else
{
lean_object* v___x_913_; lean_object* v_modules_914_; lean_object* v___x_915_; lean_object* v_a_916_; lean_object* v___x_917_; lean_object* v_toImport_918_; lean_object* v_module_919_; lean_object* v___x_920_; uint8_t v___x_921_; lean_object* v___x_922_; 
v___x_913_ = l_Lean_Environment_header(v___x_902_);
v_modules_914_ = lean_ctor_get(v___x_913_, 3);
lean_inc_ref(v_modules_914_);
lean_dec_ref(v___x_913_);
v___x_915_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_916_ = lean_array_uget_borrowed(v_as_904_, v_i_906_);
v___x_917_ = lean_array_get(v___x_915_, v_modules_914_, v_a_916_);
lean_dec_ref(v_modules_914_);
v_toImport_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc_ref(v_toImport_918_);
lean_dec(v___x_917_);
v_module_919_ = lean_ctor_get(v_toImport_918_, 0);
lean_inc(v_module_919_);
lean_dec_ref(v_toImport_918_);
v___x_920_ = lean_box(0);
v___x_921_ = 0;
lean_inc(v_declName_903_);
v___x_922_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_919_, v___x_921_, v_declName_903_, v___y_908_, v___y_909_);
if (lean_obj_tag(v___x_922_) == 0)
{
size_t v___x_923_; size_t v___x_924_; 
lean_dec_ref_known(v___x_922_, 1);
v___x_923_ = ((size_t)1ULL);
v___x_924_ = lean_usize_add(v_i_906_, v___x_923_);
v_i_906_ = v___x_924_;
v_b_907_ = v___x_920_;
goto _start;
}
else
{
lean_dec(v_declName_903_);
return v___x_922_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5___boxed(lean_object* v___x_926_, lean_object* v_declName_927_, lean_object* v_as_928_, lean_object* v_sz_929_, lean_object* v_i_930_, lean_object* v_b_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
size_t v_sz_boxed_935_; size_t v_i_boxed_936_; lean_object* v_res_937_; 
v_sz_boxed_935_ = lean_unbox_usize(v_sz_929_);
lean_dec(v_sz_929_);
v_i_boxed_936_ = lean_unbox_usize(v_i_930_);
lean_dec(v_i_930_);
v_res_937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v___x_926_, v_declName_927_, v_as_928_, v_sz_boxed_935_, v_i_boxed_936_, v_b_931_, v___y_932_, v___y_933_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec_ref(v_as_928_);
lean_dec_ref(v___x_926_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg(lean_object* v_a_938_, lean_object* v_x_939_){
_start:
{
if (lean_obj_tag(v_x_939_) == 0)
{
lean_object* v___x_940_; 
v___x_940_ = lean_box(0);
return v___x_940_;
}
else
{
lean_object* v_key_941_; lean_object* v_value_942_; lean_object* v_tail_943_; uint8_t v___x_944_; 
v_key_941_ = lean_ctor_get(v_x_939_, 0);
v_value_942_ = lean_ctor_get(v_x_939_, 1);
v_tail_943_ = lean_ctor_get(v_x_939_, 2);
v___x_944_ = lean_name_eq(v_key_941_, v_a_938_);
if (v___x_944_ == 0)
{
v_x_939_ = v_tail_943_;
goto _start;
}
else
{
lean_object* v___x_946_; 
lean_inc(v_value_942_);
v___x_946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_946_, 0, v_value_942_);
return v___x_946_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg___boxed(lean_object* v_a_947_, lean_object* v_x_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg(v_a_947_, v_x_948_);
lean_dec(v_x_948_);
lean_dec(v_a_947_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object* v_m_950_, lean_object* v_a_951_){
_start:
{
lean_object* v_buckets_952_; lean_object* v___x_953_; uint64_t v___y_955_; 
v_buckets_952_ = lean_ctor_get(v_m_950_, 1);
v___x_953_ = lean_array_get_size(v_buckets_952_);
if (lean_obj_tag(v_a_951_) == 0)
{
uint64_t v___x_969_; 
v___x_969_ = 1723ULL;
v___y_955_ = v___x_969_;
goto v___jp_954_;
}
else
{
uint64_t v_hash_970_; 
v_hash_970_ = lean_ctor_get_uint64(v_a_951_, sizeof(void*)*2);
v___y_955_ = v_hash_970_;
goto v___jp_954_;
}
v___jp_954_:
{
uint64_t v___x_956_; uint64_t v___x_957_; uint64_t v_fold_958_; uint64_t v___x_959_; uint64_t v___x_960_; uint64_t v___x_961_; size_t v___x_962_; size_t v___x_963_; size_t v___x_964_; size_t v___x_965_; size_t v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_956_ = 32ULL;
v___x_957_ = lean_uint64_shift_right(v___y_955_, v___x_956_);
v_fold_958_ = lean_uint64_xor(v___y_955_, v___x_957_);
v___x_959_ = 16ULL;
v___x_960_ = lean_uint64_shift_right(v_fold_958_, v___x_959_);
v___x_961_ = lean_uint64_xor(v_fold_958_, v___x_960_);
v___x_962_ = lean_uint64_to_usize(v___x_961_);
v___x_963_ = lean_usize_of_nat(v___x_953_);
v___x_964_ = ((size_t)1ULL);
v___x_965_ = lean_usize_sub(v___x_963_, v___x_964_);
v___x_966_ = lean_usize_land(v___x_962_, v___x_965_);
v___x_967_ = lean_array_uget_borrowed(v_buckets_952_, v___x_966_);
v___x_968_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg(v_a_951_, v___x_967_);
return v___x_968_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object* v_m_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_971_, v_a_972_);
lean_dec(v_a_972_);
lean_dec_ref(v_m_971_);
return v_res_973_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0(void){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Std_HashMap_instInhabited___redArg();
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object* v_declName_977_, uint8_t v_isMeta_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v_env_987_; lean_object* v___y_989_; lean_object* v___x_1002_; 
v___x_982_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0);
v___x_983_ = lean_st_ref_get(v___y_980_);
v_env_987_ = lean_ctor_get(v___x_983_, 0);
lean_inc_ref(v_env_987_);
lean_dec(v___x_983_);
v___x_1002_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_987_, v_declName_977_);
if (lean_obj_tag(v___x_1002_) == 0)
{
lean_dec_ref(v_env_987_);
lean_dec(v_declName_977_);
goto v___jp_984_;
}
else
{
lean_object* v_val_1003_; lean_object* v___x_1004_; lean_object* v_modules_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v_val_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_val_1003_);
lean_dec_ref_known(v___x_1002_, 1);
v___x_1004_ = l_Lean_Environment_header(v_env_987_);
v_modules_1005_ = lean_ctor_get(v___x_1004_, 3);
lean_inc_ref(v_modules_1005_);
lean_dec_ref(v___x_1004_);
v___x_1006_ = lean_array_get_size(v_modules_1005_);
v___x_1007_ = lean_nat_dec_lt(v_val_1003_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_dec_ref(v_modules_1005_);
lean_dec(v_val_1003_);
lean_dec_ref(v_env_987_);
lean_dec(v_declName_977_);
goto v___jp_984_;
}
else
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___y_1011_; 
v___x_1008_ = lean_array_fget(v_modules_1005_, v_val_1003_);
lean_dec(v_val_1003_);
lean_dec_ref(v_modules_1005_);
v___x_1009_ = lean_st_ref_get(v___y_980_);
if (v_isMeta_978_ == 0)
{
lean_dec(v___x_1009_);
v___y_1011_ = v_isMeta_978_;
goto v___jp_1010_;
}
else
{
lean_object* v_env_1022_; lean_object* v___x_1023_; uint8_t v___x_1024_; 
v_env_1022_ = lean_ctor_get(v___x_1009_, 0);
lean_inc_ref(v_env_1022_);
lean_dec(v___x_1009_);
v___x_1023_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1022_, v_declName_977_);
lean_inc(v_declName_977_);
v___x_1024_ = l_Lean_isMarkedMeta(v_env_1022_, v_declName_977_, v___x_1023_);
lean_dec(v___x_1023_);
if (v___x_1024_ == 0)
{
v___y_1011_ = v_isMeta_978_;
goto v___jp_1010_;
}
else
{
uint8_t v___x_1025_; 
v___x_1025_ = 0;
v___y_1011_ = v___x_1025_;
goto v___jp_1010_;
}
}
v___jp_1010_:
{
lean_object* v_toImport_1012_; lean_object* v_module_1013_; lean_object* v___x_1014_; 
v_toImport_1012_ = lean_ctor_get(v___x_1008_, 0);
lean_inc_ref(v_toImport_1012_);
lean_dec(v___x_1008_);
v_module_1013_ = lean_ctor_get(v_toImport_1012_, 0);
lean_inc(v_module_1013_);
lean_dec_ref(v_toImport_1012_);
lean_inc(v_declName_977_);
v___x_1014_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_1013_, v___y_1011_, v_declName_977_, v___y_979_, v___y_980_);
if (lean_obj_tag(v___x_1014_) == 0)
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
lean_dec_ref_known(v___x_1014_, 1);
v___x_1015_ = l_Lean_indirectModUseExt;
v___x_1016_ = lean_box(1);
v___x_1017_ = lean_box(0);
lean_inc_ref(v_env_987_);
v___x_1018_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_982_, v___x_1015_, v_env_987_, v___x_1016_, v___x_1017_);
v___x_1019_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v___x_1018_, v_declName_977_);
lean_dec(v___x_1018_);
if (lean_obj_tag(v___x_1019_) == 0)
{
lean_object* v___x_1020_; 
v___x_1020_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1));
v___y_989_ = v___x_1020_;
goto v___jp_988_;
}
else
{
lean_object* v_val_1021_; 
v_val_1021_ = lean_ctor_get(v___x_1019_, 0);
lean_inc(v_val_1021_);
lean_dec_ref_known(v___x_1019_, 1);
v___y_989_ = v_val_1021_;
goto v___jp_988_;
}
}
else
{
lean_dec_ref(v_env_987_);
lean_dec(v_declName_977_);
return v___x_1014_;
}
}
}
}
v___jp_984_:
{
lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_985_ = lean_box(0);
v___x_986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
return v___x_986_;
}
v___jp_988_:
{
lean_object* v___x_990_; size_t v_sz_991_; size_t v___x_992_; lean_object* v___x_993_; 
v___x_990_ = lean_box(0);
v_sz_991_ = lean_array_size(v___y_989_);
v___x_992_ = ((size_t)0ULL);
v___x_993_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v_env_987_, v_declName_977_, v___y_989_, v_sz_991_, v___x_992_, v___x_990_, v___y_979_, v___y_980_);
lean_dec_ref(v___y_989_);
lean_dec_ref(v_env_987_);
if (lean_obj_tag(v___x_993_) == 0)
{
lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1000_; 
v_isSharedCheck_1000_ = !lean_is_exclusive(v___x_993_);
if (v_isSharedCheck_1000_ == 0)
{
lean_object* v_unused_1001_; 
v_unused_1001_ = lean_ctor_get(v___x_993_, 0);
lean_dec(v_unused_1001_);
v___x_995_ = v___x_993_;
v_isShared_996_ = v_isSharedCheck_1000_;
goto v_resetjp_994_;
}
else
{
lean_dec(v___x_993_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1000_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v___x_998_; 
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 0, v___x_990_);
v___x_998_ = v___x_995_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v___x_990_);
v___x_998_ = v_reuseFailAlloc_999_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
return v___x_998_;
}
}
}
else
{
return v___x_993_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object* v_declName_1026_, lean_object* v_isMeta_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
uint8_t v_isMeta_boxed_1031_; lean_object* v_res_1032_; 
v_isMeta_boxed_1031_ = lean_unbox(v_isMeta_1027_);
v_res_1032_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_declName_1026_, v_isMeta_boxed_1031_, v___y_1028_, v___y_1029_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
return v_res_1032_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object* v___dummy_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__26(lean_object* v_n_u2081_1039_, lean_object* v_as_1040_, size_t v_i_1041_, size_t v_stop_1042_, lean_object* v_b_1043_){
_start:
{
lean_object* v___y_1045_; uint8_t v___x_1049_; 
v___x_1049_ = lean_usize_dec_eq(v_i_1041_, v_stop_1042_);
if (v___x_1049_ == 0)
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1050_ = lean_array_uget_borrowed(v_as_1040_, v_i_1041_);
v___x_1051_ = l_Lean_Name_getPrefix(v___x_1050_);
v___x_1052_ = l_Lean_Name_getPrefix(v_n_u2081_1039_);
v___x_1053_ = l_Lean_Name_isPrefixOf(v___x_1051_, v___x_1052_);
lean_dec(v___x_1052_);
lean_dec(v___x_1051_);
if (v___x_1053_ == 0)
{
v___y_1045_ = v_b_1043_;
goto v___jp_1044_;
}
else
{
lean_object* v___x_1054_; 
lean_inc(v___x_1050_);
v___x_1054_ = lean_array_push(v_b_1043_, v___x_1050_);
v___y_1045_ = v___x_1054_;
goto v___jp_1044_;
}
}
else
{
return v_b_1043_;
}
v___jp_1044_:
{
size_t v___x_1046_; size_t v___x_1047_; 
v___x_1046_ = ((size_t)1ULL);
v___x_1047_ = lean_usize_add(v_i_1041_, v___x_1046_);
v_i_1041_ = v___x_1047_;
v_b_1043_ = v___y_1045_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__26___boxed(lean_object* v_n_u2081_1055_, lean_object* v_as_1056_, lean_object* v_i_1057_, lean_object* v_stop_1058_, lean_object* v_b_1059_){
_start:
{
size_t v_i_boxed_1060_; size_t v_stop_boxed_1061_; lean_object* v_res_1062_; 
v_i_boxed_1060_ = lean_unbox_usize(v_i_1057_);
lean_dec(v_i_1057_);
v_stop_boxed_1061_ = lean_unbox_usize(v_stop_1058_);
lean_dec(v_stop_1058_);
v_res_1062_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__26(v_n_u2081_1055_, v_as_1056_, v_i_boxed_1060_, v_stop_boxed_1061_, v_b_1059_);
lean_dec_ref(v_as_1056_);
lean_dec(v_n_u2081_1055_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33(lean_object* v_x_1063_){
_start:
{
if (lean_obj_tag(v_x_1063_) == 0)
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_box(0);
return v___x_1064_;
}
else
{
lean_object* v_head_1065_; lean_object* v_tail_1066_; lean_object* v_fst_1067_; uint8_t v___x_1068_; 
v_head_1065_ = lean_ctor_get(v_x_1063_, 0);
v_tail_1066_ = lean_ctor_get(v_x_1063_, 1);
v_fst_1067_ = lean_ctor_get(v_head_1065_, 0);
v___x_1068_ = l_Lean_isPrivateName(v_fst_1067_);
if (v___x_1068_ == 0)
{
v_x_1063_ = v_tail_1066_;
goto _start;
}
else
{
lean_object* v___x_1070_; 
lean_inc(v_head_1065_);
v___x_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1070_, 0, v_head_1065_);
return v___x_1070_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33___boxed(lean_object* v_x_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33(v_x_1071_);
lean_dec(v_x_1071_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg(lean_object* v_opt_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v___x_1076_; uint8_t v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1076_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1074_);
v___x_1077_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_1076_, v_opt_1073_);
lean_dec_ref(v___x_1076_);
v___x_1078_ = lean_box(v___x_1077_);
v___x_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1078_);
v___x_1080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg___boxed(lean_object* v_opt_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg(v_opt_1081_, v___y_1082_);
lean_dec_ref(v___y_1082_);
lean_dec_ref(v_opt_1081_);
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49(lean_object* v_msgData_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v___x_1091_; lean_object* v_env_1092_; uint8_t v___x_1093_; lean_object* v_env_1094_; lean_object* v___x_1095_; lean_object* v_toCold_1096_; lean_object* v_mctx_1097_; lean_object* v_lctx_1098_; lean_object* v_options_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1091_ = lean_st_ref_get(v___y_1089_);
v_env_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc_ref(v_env_1092_);
lean_dec(v___x_1091_);
v___x_1093_ = 0;
v_env_1094_ = l_Lean_Environment_setRecordingDeps(v_env_1092_, v___x_1093_);
v___x_1095_ = lean_st_ref_get(v___y_1087_);
v_toCold_1096_ = lean_ctor_get(v___y_1088_, 0);
v_mctx_1097_ = lean_ctor_get(v___x_1095_, 0);
lean_inc_ref(v_mctx_1097_);
lean_dec(v___x_1095_);
v_lctx_1098_ = lean_ctor_get(v___y_1086_, 2);
v_options_1099_ = lean_ctor_get(v_toCold_1096_, 2);
lean_inc_ref(v_options_1099_);
lean_inc_ref(v_lctx_1098_);
v___x_1100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1100_, 0, v_env_1094_);
lean_ctor_set(v___x_1100_, 1, v_mctx_1097_);
lean_ctor_set(v___x_1100_, 2, v_lctx_1098_);
lean_ctor_set(v___x_1100_, 3, v_options_1099_);
v___x_1101_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1100_);
lean_ctor_set(v___x_1101_, 1, v_msgData_1085_);
v___x_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49___boxed(lean_object* v_msgData_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49(v_msgData_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50(lean_object* v_ref_1112_, lean_object* v_msgData_1113_, uint8_t v_severity_1114_, uint8_t v_isSilent_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
lean_object* v_a_1122_; uint8_t v___y_1126_; lean_object* v___y_1127_; uint8_t v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v_toCold_1133_; lean_object* v___y_1134_; lean_object* v___y_1162_; lean_object* v___y_1163_; uint8_t v___y_1164_; uint8_t v___y_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; lean_object* v___y_1168_; lean_object* v___y_1169_; uint8_t v___y_1188_; lean_object* v___y_1189_; lean_object* v___y_1190_; uint8_t v___y_1191_; uint8_t v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; uint8_t v___y_1198_; uint8_t v___y_1199_; uint8_t v___x_1209_; uint8_t v___y_1211_; uint8_t v___x_1217_; 
v___x_1209_ = 2;
v___x_1217_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1114_, v___x_1209_);
if (v___x_1217_ == 0)
{
v___y_1211_ = v___x_1217_;
goto v___jp_1210_;
}
else
{
uint8_t v___x_1218_; 
lean_inc_ref(v_msgData_1113_);
v___x_1218_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1113_);
if (v___x_1218_ == 0)
{
v___y_1211_ = v___x_1218_;
goto v___jp_1210_;
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
lean_dec_ref(v_msgData_1113_);
v___x_1219_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___closed__0));
v___x_1220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
return v___x_1220_;
}
}
v___jp_1121_:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1123_, 0, v_a_1122_);
v___x_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
return v___x_1124_;
}
v___jp_1125_:
{
lean_object* v_currNamespace_1135_; lean_object* v_openDecls_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v_env_1141_; lean_object* v_nextMacroScope_1142_; lean_object* v_ngen_1143_; lean_object* v_auxDeclNGen_1144_; lean_object* v_traceState_1145_; lean_object* v_cache_1146_; lean_object* v_recordedDeps_1147_; lean_object* v_messages_1148_; lean_object* v_infoState_1149_; lean_object* v_snapshotTasks_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1160_; 
v_currNamespace_1135_ = lean_ctor_get(v_toCold_1133_, 4);
v_openDecls_1136_ = lean_ctor_get(v_toCold_1133_, 5);
lean_inc(v_openDecls_1136_);
lean_inc(v_currNamespace_1135_);
v___x_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1137_, 0, v_currNamespace_1135_);
lean_ctor_set(v___x_1137_, 1, v_openDecls_1136_);
v___x_1138_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v___y_1130_);
lean_inc_ref(v___y_1132_);
lean_inc_ref(v___y_1127_);
v___x_1139_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1139_, 0, v___y_1127_);
lean_ctor_set(v___x_1139_, 1, v___y_1129_);
lean_ctor_set(v___x_1139_, 2, v___y_1131_);
lean_ctor_set(v___x_1139_, 3, v___y_1132_);
lean_ctor_set(v___x_1139_, 4, v___x_1138_);
lean_ctor_set_uint8(v___x_1139_, sizeof(void*)*5, v___y_1126_);
lean_ctor_set_uint8(v___x_1139_, sizeof(void*)*5 + 1, v___y_1128_);
lean_ctor_set_uint8(v___x_1139_, sizeof(void*)*5 + 2, v_isSilent_1115_);
v___x_1140_ = lean_st_ref_take(v___y_1134_);
v_env_1141_ = lean_ctor_get(v___x_1140_, 0);
v_nextMacroScope_1142_ = lean_ctor_get(v___x_1140_, 1);
v_ngen_1143_ = lean_ctor_get(v___x_1140_, 2);
v_auxDeclNGen_1144_ = lean_ctor_get(v___x_1140_, 3);
v_traceState_1145_ = lean_ctor_get(v___x_1140_, 4);
v_cache_1146_ = lean_ctor_get(v___x_1140_, 5);
v_recordedDeps_1147_ = lean_ctor_get(v___x_1140_, 6);
v_messages_1148_ = lean_ctor_get(v___x_1140_, 7);
v_infoState_1149_ = lean_ctor_get(v___x_1140_, 8);
v_snapshotTasks_1150_ = lean_ctor_get(v___x_1140_, 9);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1152_ = v___x_1140_;
v_isShared_1153_ = v_isSharedCheck_1160_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_snapshotTasks_1150_);
lean_inc(v_infoState_1149_);
lean_inc(v_messages_1148_);
lean_inc(v_recordedDeps_1147_);
lean_inc(v_cache_1146_);
lean_inc(v_traceState_1145_);
lean_inc(v_auxDeclNGen_1144_);
lean_inc(v_ngen_1143_);
lean_inc(v_nextMacroScope_1142_);
lean_inc(v_env_1141_);
lean_dec(v___x_1140_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1160_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1157_; 
v___x_1154_ = lean_box(0);
v___x_1155_ = l_Lean_MessageLog_add(v___x_1139_, v_messages_1148_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 7, v___x_1155_);
v___x_1157_ = v___x_1152_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_env_1141_);
lean_ctor_set(v_reuseFailAlloc_1159_, 1, v_nextMacroScope_1142_);
lean_ctor_set(v_reuseFailAlloc_1159_, 2, v_ngen_1143_);
lean_ctor_set(v_reuseFailAlloc_1159_, 3, v_auxDeclNGen_1144_);
lean_ctor_set(v_reuseFailAlloc_1159_, 4, v_traceState_1145_);
lean_ctor_set(v_reuseFailAlloc_1159_, 5, v_cache_1146_);
lean_ctor_set(v_reuseFailAlloc_1159_, 6, v_recordedDeps_1147_);
lean_ctor_set(v_reuseFailAlloc_1159_, 7, v___x_1155_);
lean_ctor_set(v_reuseFailAlloc_1159_, 8, v_infoState_1149_);
lean_ctor_set(v_reuseFailAlloc_1159_, 9, v_snapshotTasks_1150_);
v___x_1157_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
lean_object* v___x_1158_; 
v___x_1158_ = lean_st_ref_put(v___y_1134_, v___x_1157_);
v_a_1122_ = v___x_1154_;
goto v___jp_1121_;
}
}
}
v___jp_1161_:
{
lean_object* v_fileName_1170_; lean_object* v_fileMap_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_a_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1186_; 
v_fileName_1170_ = lean_ctor_get(v___y_1168_, 0);
v_fileMap_1171_ = lean_ctor_get(v___y_1168_, 1);
v___x_1172_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1113_);
v___x_1173_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49(v___x_1172_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_);
v_a_1174_ = lean_ctor_get(v___x_1173_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1176_ = v___x_1173_;
v_isShared_1177_ = v_isSharedCheck_1186_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_a_1174_);
lean_dec(v___x_1173_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1186_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1181_; 
lean_inc_ref_n(v_fileMap_1171_, 2);
v___x_1178_ = l_Lean_FileMap_toPosition(v_fileMap_1171_, v___y_1166_);
lean_dec(v___y_1166_);
v___x_1179_ = l_Lean_FileMap_toPosition(v_fileMap_1171_, v___y_1169_);
lean_dec(v___y_1169_);
if (v_isShared_1177_ == 0)
{
lean_ctor_set_tag(v___x_1176_, 1);
lean_ctor_set(v___x_1176_, 0, v___x_1179_);
v___x_1181_ = v___x_1176_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1179_);
v___x_1181_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
lean_object* v___x_1182_; 
v___x_1182_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0));
if (v___y_1164_ == 0)
{
lean_dec_ref(v___y_1162_);
v___y_1126_ = v___y_1165_;
v___y_1127_ = v_fileName_1170_;
v___y_1128_ = v___y_1167_;
v___y_1129_ = v___x_1178_;
v___y_1130_ = v_a_1174_;
v___y_1131_ = v___x_1181_;
v___y_1132_ = v___x_1182_;
v_toCold_1133_ = v___y_1163_;
v___y_1134_ = v___y_1119_;
goto v___jp_1125_;
}
else
{
uint8_t v___x_1183_; 
lean_inc(v_a_1174_);
v___x_1183_ = l_Lean_MessageData_hasTag(v___y_1162_, v_a_1174_);
if (v___x_1183_ == 0)
{
lean_object* v___x_1184_; 
lean_dec_ref(v___x_1181_);
lean_dec_ref(v___x_1178_);
lean_dec(v_a_1174_);
v___x_1184_ = lean_box(0);
v_a_1122_ = v___x_1184_;
goto v___jp_1121_;
}
else
{
v___y_1126_ = v___y_1165_;
v___y_1127_ = v_fileName_1170_;
v___y_1128_ = v___y_1167_;
v___y_1129_ = v___x_1178_;
v___y_1130_ = v_a_1174_;
v___y_1131_ = v___x_1181_;
v___y_1132_ = v___x_1182_;
v_toCold_1133_ = v___y_1163_;
v___y_1134_ = v___y_1119_;
goto v___jp_1125_;
}
}
}
}
}
v___jp_1187_:
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Lean_Syntax_getTailPos_x3f(v___y_1193_, v___y_1191_);
lean_dec(v___y_1193_);
if (lean_obj_tag(v___x_1195_) == 0)
{
lean_inc(v___y_1194_);
v___y_1162_ = v___y_1189_;
v___y_1163_ = v___y_1190_;
v___y_1164_ = v___y_1188_;
v___y_1165_ = v___y_1191_;
v___y_1166_ = v___y_1194_;
v___y_1167_ = v___y_1192_;
v___y_1168_ = v___y_1190_;
v___y_1169_ = v___y_1194_;
goto v___jp_1161_;
}
else
{
lean_object* v_val_1196_; 
v_val_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_val_1196_);
lean_dec_ref_known(v___x_1195_, 1);
v___y_1162_ = v___y_1189_;
v___y_1163_ = v___y_1190_;
v___y_1164_ = v___y_1188_;
v___y_1165_ = v___y_1191_;
v___y_1166_ = v___y_1194_;
v___y_1167_ = v___y_1192_;
v___y_1168_ = v___y_1190_;
v___y_1169_ = v_val_1196_;
goto v___jp_1161_;
}
}
v___jp_1197_:
{
lean_object* v_toCold_1200_; lean_object* v_ref_1201_; uint8_t v_suppressElabErrors_1202_; lean_object* v___x_1203_; lean_object* v___f_1204_; lean_object* v_ref_1205_; lean_object* v___x_1206_; 
v_toCold_1200_ = lean_ctor_get(v___y_1118_, 0);
v_ref_1201_ = lean_ctor_get(v___y_1118_, 2);
v_suppressElabErrors_1202_ = lean_ctor_get_uint8(v___y_1118_, sizeof(void*)*3 + 2);
v___x_1203_ = lean_box(v_suppressElabErrors_1202_);
v___f_1204_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1204_, 0, v___x_1203_);
v_ref_1205_ = l_Lean_replaceRef(v_ref_1112_, v_ref_1201_);
v___x_1206_ = l_Lean_Syntax_getPos_x3f(v_ref_1205_, v___y_1198_);
if (lean_obj_tag(v___x_1206_) == 0)
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_unsigned_to_nat(0u);
v___y_1188_ = v_suppressElabErrors_1202_;
v___y_1189_ = v___f_1204_;
v___y_1190_ = v_toCold_1200_;
v___y_1191_ = v___y_1198_;
v___y_1192_ = v___y_1199_;
v___y_1193_ = v_ref_1205_;
v___y_1194_ = v___x_1207_;
goto v___jp_1187_;
}
else
{
lean_object* v_val_1208_; 
v_val_1208_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_val_1208_);
lean_dec_ref_known(v___x_1206_, 1);
v___y_1188_ = v_suppressElabErrors_1202_;
v___y_1189_ = v___f_1204_;
v___y_1190_ = v_toCold_1200_;
v___y_1191_ = v___y_1198_;
v___y_1192_ = v___y_1199_;
v___y_1193_ = v_ref_1205_;
v___y_1194_ = v_val_1208_;
goto v___jp_1187_;
}
}
v___jp_1210_:
{
uint8_t v___x_1212_; uint8_t v___x_1213_; 
v___x_1212_ = 1;
v___x_1213_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1114_, v___x_1212_);
if (v___x_1213_ == 0)
{
v___y_1198_ = v___y_1211_;
v___y_1199_ = v_severity_1114_;
goto v___jp_1197_;
}
else
{
lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1214_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1118_);
v___x_1215_ = l_Lean_warningAsError;
v___x_1216_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_1214_, v___x_1215_);
lean_dec_ref(v___x_1214_);
if (v___x_1216_ == 0)
{
v___y_1198_ = v___y_1211_;
v___y_1199_ = v_severity_1114_;
goto v___jp_1197_;
}
else
{
v___y_1198_ = v___y_1211_;
v___y_1199_ = v___x_1209_;
goto v___jp_1197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___boxed(lean_object* v_ref_1221_, lean_object* v_msgData_1222_, lean_object* v_severity_1223_, lean_object* v_isSilent_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
uint8_t v_severity_boxed_1230_; uint8_t v_isSilent_boxed_1231_; lean_object* v_res_1232_; 
v_severity_boxed_1230_ = lean_unbox(v_severity_1223_);
v_isSilent_boxed_1231_ = lean_unbox(v_isSilent_1224_);
v_res_1232_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50(v_ref_1221_, v_msgData_1222_, v_severity_boxed_1230_, v_isSilent_boxed_1231_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v___y_1225_);
lean_dec(v_ref_1221_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48(lean_object* v_msgData_1233_, uint8_t v_severity_1234_, uint8_t v_isSilent_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v_ref_1241_; lean_object* v___x_1242_; 
v_ref_1241_ = lean_ctor_get(v___y_1238_, 2);
v___x_1242_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50(v_ref_1241_, v_msgData_1233_, v_severity_1234_, v_isSilent_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48___boxed(lean_object* v_msgData_1243_, lean_object* v_severity_1244_, lean_object* v_isSilent_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
uint8_t v_severity_boxed_1251_; uint8_t v_isSilent_boxed_1252_; lean_object* v_res_1253_; 
v_severity_boxed_1251_ = lean_unbox(v_severity_1244_);
v_isSilent_boxed_1252_ = lean_unbox(v_isSilent_1245_);
v_res_1253_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48(v_msgData_1243_, v_severity_boxed_1251_, v_isSilent_boxed_1252_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46(lean_object* v_msgData_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_){
_start:
{
uint8_t v___x_1260_; uint8_t v___x_1261_; lean_object* v___x_1262_; 
v___x_1260_ = 1;
v___x_1261_ = 0;
v___x_1262_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48(v_msgData_1254_, v___x_1260_, v___x_1261_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46___boxed(lean_object* v_msgData_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46(v_msgData_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
return v_res_1269_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1(void){
_start:
{
lean_object* v___x_1271_; lean_object* v___x_1272_; 
v___x_1271_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__0));
v___x_1272_ = l_Lean_stringToMessageData(v___x_1271_);
return v___x_1272_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3(void){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1274_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__2));
v___x_1275_ = l_Lean_stringToMessageData(v___x_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42(lean_object* v_id_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
lean_object* v___x_1282_; lean_object* v_env_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1306_; 
v___x_1282_ = lean_st_ref_get(v___y_1280_);
v_env_1283_ = lean_ctor_get(v___x_1282_, 0);
lean_inc_ref(v_env_1283_);
lean_dec(v___x_1282_);
v___x_1284_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1285_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg(v___x_1284_, v___y_1279_);
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1288_ = v___x_1285_;
v_isShared_1289_ = v_isSharedCheck_1306_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1285_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1306_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
uint8_t v_isExporting_1295_; 
v_isExporting_1295_ = lean_ctor_get_uint8(v_env_1283_, sizeof(void*)*13);
lean_dec_ref(v_env_1283_);
if (v_isExporting_1295_ == 0)
{
lean_dec(v_a_1286_);
lean_dec(v_id_1276_);
goto v___jp_1290_;
}
else
{
lean_object* v_val_1296_; uint8_t v___x_1297_; 
v_val_1296_ = lean_ctor_get(v_a_1286_, 0);
lean_inc(v_val_1296_);
lean_dec(v_a_1286_);
v___x_1297_ = l_Lean_isPrivateName(v_id_1276_);
if (v___x_1297_ == 0)
{
lean_dec(v_val_1296_);
lean_dec(v_id_1276_);
goto v___jp_1290_;
}
else
{
uint8_t v___x_1298_; 
v___x_1298_ = lean_unbox(v_val_1296_);
lean_dec(v_val_1296_);
if (v___x_1298_ == 0)
{
lean_dec(v_id_1276_);
goto v___jp_1290_;
}
else
{
lean_object* v___x_1299_; uint8_t v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
lean_del_object(v___x_1288_);
v___x_1299_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1);
v___x_1300_ = 0;
v___x_1301_ = l_Lean_MessageData_ofConstName(v_id_1276_, v___x_1300_);
v___x_1302_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1299_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3);
v___x_1304_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1302_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
v___x_1305_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46(v___x_1304_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
return v___x_1305_;
}
}
}
v___jp_1290_:
{
lean_object* v___x_1291_; lean_object* v___x_1293_; 
v___x_1291_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__46_spec__48_spec__50___closed__0));
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 0, v___x_1291_);
v___x_1293_ = v___x_1288_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v___x_1291_);
v___x_1293_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
return v___x_1293_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___boxed(lean_object* v_id_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42(v_id_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36(lean_object* v_id_1314_, uint8_t v_enableLog_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v___x_1321_; lean_object* v_toCold_1322_; lean_object* v_env_1323_; lean_object* v_currNamespace_1324_; lean_object* v_openDecls_1325_; lean_object* v___x_1326_; lean_object* v_res_1327_; lean_object* v___x_1331_; 
v___x_1321_ = lean_st_ref_get(v___y_1319_);
v_toCold_1322_ = lean_ctor_get(v___y_1318_, 0);
v_env_1323_ = lean_ctor_get(v___x_1321_, 0);
lean_inc_ref(v_env_1323_);
lean_dec(v___x_1321_);
v_currNamespace_1324_ = lean_ctor_get(v_toCold_1322_, 4);
v_openDecls_1325_ = lean_ctor_get(v_toCold_1322_, 5);
v___x_1326_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1318_);
lean_inc(v_openDecls_1325_);
lean_inc(v_currNamespace_1324_);
v_res_1327_ = l_Lean_ResolveName_resolveGlobalName(v_env_1323_, v___x_1326_, v_currNamespace_1324_, v_openDecls_1325_, v_id_1314_);
lean_dec_ref(v___x_1326_);
v___x_1331_ = lean_st_ref_get(v___y_1319_);
if (v_enableLog_1315_ == 0)
{
lean_dec(v___x_1331_);
goto v___jp_1328_;
}
else
{
lean_object* v_env_1332_; uint8_t v_isExporting_1333_; 
v_env_1332_ = lean_ctor_get(v___x_1331_, 0);
lean_inc_ref(v_env_1332_);
lean_dec(v___x_1331_);
v_isExporting_1333_ = lean_ctor_get_uint8(v_env_1332_, sizeof(void*)*13);
lean_dec_ref(v_env_1332_);
if (v_isExporting_1333_ == 0)
{
goto v___jp_1328_;
}
else
{
lean_object* v___x_1334_; 
v___x_1334_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33(v_res_1327_);
if (lean_obj_tag(v___x_1334_) == 1)
{
lean_object* v_val_1335_; lean_object* v_fst_1336_; lean_object* v___x_1337_; 
v_val_1335_ = lean_ctor_get(v___x_1334_, 0);
lean_inc(v_val_1335_);
lean_dec_ref_known(v___x_1334_, 1);
v_fst_1336_ = lean_ctor_get(v_val_1335_, 0);
lean_inc(v_fst_1336_);
lean_dec(v_val_1335_);
v___x_1337_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42(v_fst_1336_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
if (lean_obj_tag(v___x_1337_) == 0)
{
lean_object* v_a_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1346_; 
v_a_1338_ = lean_ctor_get(v___x_1337_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1337_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1340_ = v___x_1337_;
v_isShared_1341_ = v_isSharedCheck_1346_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_a_1338_);
lean_dec(v___x_1337_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1346_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
if (lean_obj_tag(v_a_1338_) == 0)
{
lean_object* v___x_1342_; lean_object* v___x_1344_; 
lean_dec(v_res_1327_);
v___x_1342_ = lean_box(0);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 0, v___x_1342_);
v___x_1344_ = v___x_1340_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1342_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
else
{
lean_dec_ref_known(v_a_1338_, 1);
lean_del_object(v___x_1340_);
goto v___jp_1328_;
}
}
}
else
{
lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
lean_dec(v_res_1327_);
v_a_1347_ = lean_ctor_get(v___x_1337_, 0);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1337_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___x_1337_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v___x_1337_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
}
else
{
lean_dec(v___x_1334_);
goto v___jp_1328_;
}
}
}
v___jp_1328_:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1329_, 0, v_res_1327_);
v___x_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36___boxed(lean_object* v_id_1355_, lean_object* v_enableLog_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
uint8_t v_enableLog_boxed_1362_; lean_object* v_res_1363_; 
v_enableLog_boxed_1362_ = lean_unbox(v_enableLog_1356_);
v_res_1363_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36(v_id_1355_, v_enableLog_boxed_1362_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0(lean_object* v___x_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1364_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0___boxed(lean_object* v___x_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___lam__0(v___x_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27(lean_object* v_n_u2080_1382_, lean_object* v_filter_1383_, lean_object* v_view_x3f_1384_, lean_object* v_n_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v___y_1395_; lean_object* v___y_1396_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1461_; 
if (lean_obj_tag(v_view_x3f_1384_) == 1)
{
lean_object* v_val_1488_; lean_object* v_imported_1489_; lean_object* v_ctx_1490_; lean_object* v_scopes_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1499_; 
v_val_1488_ = lean_ctor_get(v_view_x3f_1384_, 0);
lean_inc(v_val_1488_);
lean_dec_ref_known(v_view_x3f_1384_, 1);
v_imported_1489_ = lean_ctor_get(v_val_1488_, 1);
v_ctx_1490_ = lean_ctor_get(v_val_1488_, 2);
v_scopes_1491_ = lean_ctor_get(v_val_1488_, 3);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_val_1488_);
if (v_isSharedCheck_1499_ == 0)
{
lean_object* v_unused_1500_; 
v_unused_1500_ = lean_ctor_get(v_val_1488_, 0);
lean_dec(v_unused_1500_);
v___x_1493_ = v_val_1488_;
v_isShared_1494_ = v_isSharedCheck_1499_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_scopes_1491_);
lean_inc(v_ctx_1490_);
lean_inc(v_imported_1489_);
lean_dec(v_val_1488_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1499_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 0, v_n_1385_);
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_n_1385_);
lean_ctor_set(v_reuseFailAlloc_1498_, 1, v_imported_1489_);
lean_ctor_set(v_reuseFailAlloc_1498_, 2, v_ctx_1490_);
lean_ctor_set(v_reuseFailAlloc_1498_, 3, v_scopes_1491_);
v___x_1496_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Lean_MacroScopesView_review(v___x_1496_);
v___y_1461_ = v___x_1497_;
goto v___jp_1460_;
}
}
}
else
{
lean_dec(v_view_x3f_1384_);
v___y_1461_ = v_n_1385_;
goto v___jp_1460_;
}
v___jp_1391_:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1392_ = lean_box(0);
v___x_1393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
return v___x_1393_;
}
v___jp_1394_:
{
lean_object* v___x_1397_; 
lean_inc_ref(v___y_1396_);
lean_inc(v___y_1389_);
lean_inc_ref(v___y_1388_);
lean_inc(v___y_1387_);
lean_inc_ref(v___y_1386_);
v___x_1397_ = lean_apply_5(v___y_1396_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, lean_box(0));
if (lean_obj_tag(v___x_1397_) == 0)
{
lean_object* v_a_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1417_; 
v_a_1398_ = lean_ctor_get(v___x_1397_, 0);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1397_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1400_ = v___x_1397_;
v_isShared_1401_ = v_isSharedCheck_1417_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_a_1398_);
lean_dec(v___x_1397_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1417_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
if (lean_obj_tag(v_a_1398_) == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1404_; 
lean_dec(v___y_1395_);
v___x_1402_ = lean_box(0);
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 0, v___x_1402_);
v___x_1404_ = v___x_1400_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___x_1402_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
else
{
lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1415_; 
v_isSharedCheck_1415_ = !lean_is_exclusive(v_a_1398_);
if (v_isSharedCheck_1415_ == 0)
{
lean_object* v_unused_1416_; 
v_unused_1416_ = lean_ctor_get(v_a_1398_, 0);
lean_dec(v_unused_1416_);
v___x_1407_ = v_a_1398_;
v_isShared_1408_ = v_isSharedCheck_1415_;
goto v_resetjp_1406_;
}
else
{
lean_dec(v_a_1398_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1415_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v___y_1395_);
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___y_1395_);
v___x_1410_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 0, v___x_1410_);
v___x_1412_ = v___x_1400_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
}
}
}
else
{
lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1425_; 
lean_dec(v___y_1395_);
v_a_1418_ = lean_ctor_get(v___x_1397_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1397_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1420_ = v___x_1397_;
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_dec(v___x_1397_);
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
v___jp_1426_:
{
lean_object* v___x_1429_; 
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1389_);
lean_inc_ref(v___y_1388_);
lean_inc(v___y_1387_);
lean_inc_ref(v___y_1386_);
v___x_1429_ = lean_apply_5(v___y_1428_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, lean_box(0));
if (lean_obj_tag(v___x_1429_) == 0)
{
lean_object* v_a_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1451_; 
v_a_1430_ = lean_ctor_get(v___x_1429_, 0);
v_isSharedCheck_1451_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1451_ == 0)
{
v___x_1432_ = v___x_1429_;
v_isShared_1433_ = v_isSharedCheck_1451_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_a_1430_);
lean_dec(v___x_1429_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1451_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
if (lean_obj_tag(v_a_1430_) == 0)
{
lean_object* v___x_1434_; lean_object* v___x_1436_; 
lean_dec(v___y_1427_);
lean_dec_ref(v_filter_1383_);
v___x_1434_ = lean_box(0);
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 0, v___x_1434_);
v___x_1436_ = v___x_1432_;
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
lean_object* v___x_1438_; 
lean_dec_ref_known(v_a_1430_, 1);
lean_del_object(v___x_1432_);
lean_inc(v___y_1389_);
lean_inc_ref(v___y_1388_);
lean_inc(v___y_1387_);
lean_inc_ref(v___y_1386_);
lean_inc(v___y_1427_);
v___x_1438_ = lean_apply_6(v_filter_1383_, v___y_1427_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, lean_box(0));
if (lean_obj_tag(v___x_1438_) == 0)
{
lean_object* v_a_1439_; uint8_t v___x_1440_; 
v_a_1439_ = lean_ctor_get(v___x_1438_, 0);
lean_inc(v_a_1439_);
lean_dec_ref_known(v___x_1438_, 1);
v___x_1440_ = lean_unbox(v_a_1439_);
lean_dec(v_a_1439_);
if (v___x_1440_ == 0)
{
lean_object* v___f_1441_; 
v___f_1441_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__0));
v___y_1395_ = v___y_1427_;
v___y_1396_ = v___f_1441_;
goto v___jp_1394_;
}
else
{
lean_object* v___f_1442_; 
v___f_1442_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__1));
v___y_1395_ = v___y_1427_;
v___y_1396_ = v___f_1442_;
goto v___jp_1394_;
}
}
else
{
lean_object* v_a_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1450_; 
lean_dec(v___y_1427_);
v_a_1443_ = lean_ctor_get(v___x_1438_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1438_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1445_ = v___x_1438_;
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_a_1443_);
lean_dec(v___x_1438_);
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
else
{
lean_object* v_a_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1459_; 
lean_dec(v___y_1427_);
lean_dec_ref(v_filter_1383_);
v_a_1452_ = lean_ctor_get(v___x_1429_, 0);
v_isSharedCheck_1459_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1459_ == 0)
{
v___x_1454_ = v___x_1429_;
v_isShared_1455_ = v_isSharedCheck_1459_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_a_1452_);
lean_dec(v___x_1429_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1459_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1457_; 
if (v_isShared_1455_ == 0)
{
v___x_1457_ = v___x_1454_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v_a_1452_);
v___x_1457_ = v_reuseFailAlloc_1458_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
return v___x_1457_;
}
}
}
}
v___jp_1460_:
{
uint8_t v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = 0;
lean_inc(v___y_1461_);
v___x_1463_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36(v___y_1461_, v___x_1462_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
if (lean_obj_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1479_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1479_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1466_ = v___x_1463_;
v_isShared_1467_ = v_isSharedCheck_1479_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1479_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
if (lean_obj_tag(v_a_1464_) == 0)
{
lean_object* v___x_1468_; lean_object* v___x_1470_; 
lean_dec(v___y_1461_);
lean_dec_ref(v_filter_1383_);
v___x_1468_ = lean_box(0);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 0, v___x_1468_);
v___x_1470_ = v___x_1466_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1468_);
v___x_1470_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
return v___x_1470_;
}
}
else
{
lean_object* v_val_1472_; 
lean_del_object(v___x_1466_);
v_val_1472_ = lean_ctor_get(v_a_1464_, 0);
lean_inc(v_val_1472_);
lean_dec_ref_known(v_a_1464_, 1);
if (lean_obj_tag(v_val_1472_) == 1)
{
lean_object* v_head_1473_; lean_object* v_tail_1474_; 
v_head_1473_ = lean_ctor_get(v_val_1472_, 0);
lean_inc(v_head_1473_);
v_tail_1474_ = lean_ctor_get(v_val_1472_, 1);
lean_inc(v_tail_1474_);
lean_dec_ref_known(v_val_1472_, 2);
if (lean_obj_tag(v_tail_1474_) == 0)
{
lean_object* v_fst_1475_; uint8_t v___x_1476_; 
v_fst_1475_ = lean_ctor_get(v_head_1473_, 0);
lean_inc(v_fst_1475_);
lean_dec(v_head_1473_);
v___x_1476_ = lean_name_eq(v_fst_1475_, v_n_u2080_1382_);
lean_dec(v_fst_1475_);
if (v___x_1476_ == 0)
{
lean_object* v___f_1477_; 
v___f_1477_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__0));
v___y_1427_ = v___y_1461_;
v___y_1428_ = v___f_1477_;
goto v___jp_1426_;
}
else
{
lean_object* v___f_1478_; 
v___f_1478_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__1));
v___y_1427_ = v___y_1461_;
v___y_1428_ = v___f_1478_;
goto v___jp_1426_;
}
}
else
{
lean_dec(v_tail_1474_);
lean_dec(v_head_1473_);
lean_dec(v___y_1461_);
lean_dec_ref(v_filter_1383_);
goto v___jp_1391_;
}
}
else
{
lean_dec(v_val_1472_);
lean_dec(v___y_1461_);
lean_dec_ref(v_filter_1383_);
goto v___jp_1391_;
}
}
}
}
else
{
lean_object* v_a_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1487_; 
lean_dec(v___y_1461_);
lean_dec_ref(v_filter_1383_);
v_a_1480_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1487_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1482_ = v___x_1463_;
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_a_1480_);
lean_dec(v___x_1463_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v___x_1485_; 
if (v_isShared_1483_ == 0)
{
v___x_1485_ = v___x_1482_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_a_1480_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___boxed(lean_object* v_n_u2080_1501_, lean_object* v_filter_1502_, lean_object* v_view_x3f_1503_, lean_object* v_n_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27(v_n_u2080_1501_, v_filter_1502_, v_view_x3f_1503_, v_n_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v_n_u2080_1501_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg(lean_object* v_n_u2080_1511_, lean_object* v_filter_1512_, lean_object* v_view_x3f_1513_, lean_object* v_a_1514_, lean_object* v_b_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v___x_1521_; lean_object* v_it_1523_; lean_object* v_out_1524_; lean_object* v___x_1564_; 
v___x_1521_ = lean_box(0);
v___x_1564_ = lean_box(0);
switch(lean_obj_tag(v_a_1514_))
{
case 0:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_dec(v_view_x3f_1513_);
lean_dec_ref(v_filter_1512_);
v___x_1565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1565_, 0, v_b_1515_);
v___x_1566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1565_);
return v___x_1566_;
}
case 1:
{
lean_object* v_pre_1567_; lean_object* v_str_1568_; lean_object* v___x_1569_; 
v_pre_1567_ = lean_ctor_get(v_a_1514_, 0);
lean_inc(v_pre_1567_);
v_str_1568_ = lean_ctor_get(v_a_1514_, 1);
lean_inc_ref(v_str_1568_);
lean_dec_ref_known(v_a_1514_, 2);
v___x_1569_ = l_Lean_Name_str___override(v___x_1564_, v_str_1568_);
v_it_1523_ = v_pre_1567_;
v_out_1524_ = v___x_1569_;
goto v___jp_1522_;
}
default: 
{
lean_object* v_pre_1570_; lean_object* v_i_1571_; lean_object* v___x_1572_; 
v_pre_1570_ = lean_ctor_get(v_a_1514_, 0);
lean_inc(v_pre_1570_);
v_i_1571_ = lean_ctor_get(v_a_1514_, 1);
lean_inc(v_i_1571_);
lean_dec_ref_known(v_a_1514_, 2);
v___x_1572_ = l_Lean_Name_num___override(v___x_1564_, v_i_1571_);
v_it_1523_ = v_pre_1570_;
v_out_1524_ = v___x_1572_;
goto v___jp_1522_;
}
}
v___jp_1522_:
{
lean_object* v_snd_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1562_; 
v_snd_1525_ = lean_ctor_get(v_b_1515_, 1);
v_isSharedCheck_1562_ = !lean_is_exclusive(v_b_1515_);
if (v_isSharedCheck_1562_ == 0)
{
lean_object* v_unused_1563_; 
v_unused_1563_ = lean_ctor_get(v_b_1515_, 0);
lean_dec(v_unused_1563_);
v___x_1527_ = v_b_1515_;
v_isShared_1528_ = v_isSharedCheck_1562_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_snd_1525_);
lean_dec(v_b_1515_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1562_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = l_Lean_Name_appendCore(v_out_1524_, v_snd_1525_);
lean_dec(v_out_1524_);
lean_inc(v___x_1529_);
lean_inc(v_view_x3f_1513_);
lean_inc_ref(v_filter_1512_);
v___x_1530_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27(v_n_u2080_1511_, v_filter_1512_, v_view_x3f_1513_, v___x_1529_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
if (lean_obj_tag(v___x_1530_) == 0)
{
lean_object* v_a_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1553_; 
v_a_1531_ = lean_ctor_get(v___x_1530_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v___x_1530_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1533_ = v___x_1530_;
v_isShared_1534_ = v_isSharedCheck_1553_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_a_1531_);
lean_dec(v___x_1530_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1553_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
if (lean_obj_tag(v_a_1531_) == 0)
{
lean_object* v___x_1536_; 
lean_del_object(v___x_1533_);
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v___x_1529_);
lean_ctor_set(v___x_1527_, 0, v___x_1521_);
v___x_1536_ = v___x_1527_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v___x_1529_);
v___x_1536_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
v_a_1514_ = v_it_1523_;
v_b_1515_ = v___x_1536_;
goto _start;
}
}
else
{
lean_object* v___x_1540_; 
lean_dec(v_it_1523_);
lean_dec(v_view_x3f_1513_);
lean_dec_ref(v_filter_1512_);
lean_inc_ref(v_a_1531_);
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v___x_1529_);
lean_ctor_set(v___x_1527_, 0, v_a_1531_);
v___x_1540_ = v___x_1527_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_a_1531_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v___x_1529_);
v___x_1540_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1550_; 
v_isSharedCheck_1550_ = !lean_is_exclusive(v_a_1531_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; 
v_unused_1551_ = lean_ctor_get(v_a_1531_, 0);
lean_dec(v_unused_1551_);
v___x_1542_ = v_a_1531_;
v_isShared_1543_ = v_isSharedCheck_1550_;
goto v_resetjp_1541_;
}
else
{
lean_dec(v_a_1531_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1550_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1545_; 
if (v_isShared_1543_ == 0)
{
lean_ctor_set(v___x_1542_, 0, v___x_1540_);
v___x_1545_ = v___x_1542_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1540_);
v___x_1545_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
lean_object* v___x_1547_; 
if (v_isShared_1534_ == 0)
{
lean_ctor_set(v___x_1533_, 0, v___x_1545_);
v___x_1547_ = v___x_1533_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v___x_1545_);
v___x_1547_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
return v___x_1547_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1561_; 
lean_dec(v___x_1529_);
lean_del_object(v___x_1527_);
lean_dec(v_it_1523_);
lean_dec(v_view_x3f_1513_);
lean_dec_ref(v_filter_1512_);
v_a_1554_ = lean_ctor_get(v___x_1530_, 0);
v_isSharedCheck_1561_ = !lean_is_exclusive(v___x_1530_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1556_ = v___x_1530_;
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_a_1554_);
lean_dec(v___x_1530_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1559_; 
if (v_isShared_1557_ == 0)
{
v___x_1559_ = v___x_1556_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_a_1554_);
v___x_1559_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
return v___x_1559_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg___boxed(lean_object* v_n_u2080_1573_, lean_object* v_filter_1574_, lean_object* v_view_x3f_1575_, lean_object* v_a_1576_, lean_object* v_b_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg(v_n_u2080_1573_, v_filter_1574_, v_view_x3f_1575_, v_a_1576_, v_b_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v_n_u2080_1573_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24(lean_object* v_n_u2080_1587_, lean_object* v_filter_1588_, lean_object* v_view_x3f_1589_, lean_object* v_n_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v___y_1597_; uint8_t v___x_1642_; 
v___x_1642_ = l_Lean_Name_hasMacroScopes(v_n_1590_);
if (v___x_1642_ == 0)
{
lean_object* v___f_1643_; 
v___f_1643_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__1));
v___y_1597_ = v___f_1643_;
goto v___jp_1596_;
}
else
{
lean_object* v___f_1644_; 
v___f_1644_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27___closed__0));
v___y_1597_ = v___f_1644_;
goto v___jp_1596_;
}
v___jp_1596_:
{
lean_object* v___x_1598_; 
lean_inc_ref(v___y_1597_);
lean_inc(v___y_1594_);
lean_inc_ref(v___y_1593_);
lean_inc(v___y_1592_);
lean_inc_ref(v___y_1591_);
v___x_1598_ = lean_apply_5(v___y_1597_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, lean_box(0));
if (lean_obj_tag(v___x_1598_) == 0)
{
lean_object* v_a_1599_; lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1633_; 
v_a_1599_ = lean_ctor_get(v___x_1598_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1598_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1601_ = v___x_1598_;
v_isShared_1602_ = v_isSharedCheck_1633_;
goto v_resetjp_1600_;
}
else
{
lean_inc(v_a_1599_);
lean_dec(v___x_1598_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1633_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
if (lean_obj_tag(v_a_1599_) == 0)
{
lean_object* v___x_1603_; lean_object* v___x_1605_; 
lean_dec(v_n_1590_);
lean_dec(v_view_x3f_1589_);
lean_dec_ref(v_filter_1588_);
v___x_1603_ = lean_box(0);
if (v_isShared_1602_ == 0)
{
lean_ctor_set(v___x_1601_, 0, v___x_1603_);
v___x_1605_ = v___x_1601_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1603_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
else
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
lean_dec_ref_known(v_a_1599_, 1);
lean_del_object(v___x_1601_);
v___x_1607_ = l_Lean_privateToUserName(v_n_1590_);
v___x_1608_ = l_Lean_Name_revIter(v___x_1607_);
lean_dec(v___x_1607_);
v___x_1609_ = lean_box(0);
v___x_1610_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___closed__0));
v___x_1611_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg(v_n_u2080_1587_, v_filter_1588_, v_view_x3f_1589_, v___x_1608_, v___x_1610_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
if (lean_obj_tag(v___x_1611_) == 0)
{
lean_object* v_a_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1624_; 
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
v_isSharedCheck_1624_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1624_ == 0)
{
v___x_1614_ = v___x_1611_;
v_isShared_1615_ = v_isSharedCheck_1624_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_a_1612_);
lean_dec(v___x_1611_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1624_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
if (lean_obj_tag(v_a_1612_) == 0)
{
lean_object* v___x_1617_; 
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 0, v___x_1609_);
v___x_1617_ = v___x_1614_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1609_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
else
{
lean_object* v_val_1619_; lean_object* v_fst_1620_; lean_object* v___x_1622_; 
v_val_1619_ = lean_ctor_get(v_a_1612_, 0);
lean_inc(v_val_1619_);
lean_dec_ref_known(v_a_1612_, 1);
v_fst_1620_ = lean_ctor_get(v_val_1619_, 0);
lean_inc(v_fst_1620_);
lean_dec(v_val_1619_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 0, v_fst_1620_);
v___x_1622_ = v___x_1614_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v_fst_1620_);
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
else
{
lean_object* v_a_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1632_; 
v_a_1625_ = lean_ctor_get(v___x_1611_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1627_ = v___x_1611_;
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_a_1625_);
lean_dec(v___x_1611_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1630_; 
if (v_isShared_1628_ == 0)
{
v___x_1630_ = v___x_1627_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_a_1625_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
}
}
}
else
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1641_; 
lean_dec(v_n_1590_);
lean_dec(v_view_x3f_1589_);
lean_dec_ref(v_filter_1588_);
v_a_1634_ = lean_ctor_get(v___x_1598_, 0);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1598_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1636_ = v___x_1598_;
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v___x_1598_);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24___boxed(lean_object* v_n_u2080_1645_, lean_object* v_filter_1646_, lean_object* v_view_x3f_1647_, lean_object* v_n_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24(v_n_u2080_1645_, v_filter_1646_, v_view_x3f_1647_, v_n_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v_n_u2080_1645_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__25(lean_object* v_n_u2080_1655_, lean_object* v_filter_1656_, lean_object* v_as_1657_, lean_object* v_i_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v___x_1664_; uint8_t v___x_1665_; 
v___x_1664_ = lean_array_get_size(v_as_1657_);
v___x_1665_ = lean_nat_dec_lt(v_i_1658_, v___x_1664_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
lean_dec(v_i_1658_);
lean_dec_ref(v_filter_1656_);
v___x_1666_ = lean_box(0);
v___x_1667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
return v___x_1667_;
}
else
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1668_ = lean_box(0);
v___x_1669_ = lean_array_fget_borrowed(v_as_1657_, v_i_1658_);
lean_inc(v___x_1669_);
lean_inc_ref(v_filter_1656_);
v___x_1670_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24(v_n_u2080_1655_, v_filter_1656_, v___x_1668_, v___x_1669_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_);
if (lean_obj_tag(v___x_1670_) == 0)
{
lean_object* v_a_1671_; 
v_a_1671_ = lean_ctor_get(v___x_1670_, 0);
if (lean_obj_tag(v_a_1671_) == 0)
{
lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_dec_ref_known(v___x_1670_, 1);
v___x_1672_ = lean_unsigned_to_nat(1u);
v___x_1673_ = lean_nat_add(v_i_1658_, v___x_1672_);
lean_dec(v_i_1658_);
v_i_1658_ = v___x_1673_;
goto _start;
}
else
{
lean_dec(v_i_1658_);
lean_dec_ref(v_filter_1656_);
return v___x_1670_;
}
}
else
{
lean_dec(v_i_1658_);
lean_dec_ref(v_filter_1656_);
return v___x_1670_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__25___boxed(lean_object* v_n_u2080_1675_, lean_object* v_filter_1676_, lean_object* v_as_1677_, lean_object* v_i_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__25(v_n_u2080_1675_, v_filter_1676_, v_as_1677_, v_i_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v_as_1677_);
lean_dec(v_n_u2080_1675_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14(lean_object* v_n_u2080_1687_, uint8_t v_fullNames_1688_, uint8_t v_allowHorizAliases_1689_, lean_object* v_filter_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_view_1696_; lean_object* v_name_1697_; lean_object* v_n_u2081_1698_; 
lean_inc(v_n_u2080_1687_);
v_view_1696_ = l_Lean_extractMacroScopes(v_n_u2080_1687_);
v_name_1697_ = lean_ctor_get(v_view_1696_, 0);
lean_inc(v_name_1697_);
v_n_u2081_1698_ = l_Lean_privateToUserName(v_name_1697_);
if (v_fullNames_1688_ == 0)
{
lean_object* v___x_1699_; lean_object* v_aliases_1701_; lean_object* v_env_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1699_ = lean_st_ref_get(v___y_1694_);
v_env_1716_ = lean_ctor_get(v___x_1699_, 0);
lean_inc_ref(v_env_1716_);
lean_dec(v___x_1699_);
lean_inc(v_n_u2080_1687_);
v___x_1717_ = l_Lean_getRevAliases(v_env_1716_, v_n_u2080_1687_);
v___x_1718_ = lean_array_mk(v___x_1717_);
if (v_allowHorizAliases_1689_ == 0)
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; uint8_t v___x_1722_; 
v___x_1719_ = lean_unsigned_to_nat(0u);
v___x_1720_ = lean_array_get_size(v___x_1718_);
v___x_1721_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___closed__0));
v___x_1722_ = lean_nat_dec_lt(v___x_1719_, v___x_1720_);
if (v___x_1722_ == 0)
{
lean_dec_ref(v___x_1718_);
v_aliases_1701_ = v___x_1721_;
goto v___jp_1700_;
}
else
{
size_t v___x_1723_; size_t v___x_1724_; lean_object* v___x_1725_; 
v___x_1723_ = ((size_t)0ULL);
v___x_1724_ = lean_usize_of_nat(v___x_1720_);
v___x_1725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__26(v_n_u2081_1698_, v___x_1718_, v___x_1723_, v___x_1724_, v___x_1721_);
lean_dec_ref(v___x_1718_);
v_aliases_1701_ = v___x_1725_;
goto v___jp_1700_;
}
}
else
{
v_aliases_1701_ = v___x_1718_;
goto v___jp_1700_;
}
v___jp_1700_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1702_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_filter_1690_);
v___x_1703_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__25(v_n_u2080_1687_, v_filter_1690_, v_aliases_1701_, v___x_1702_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
lean_dec_ref(v_aliases_1701_);
if (lean_obj_tag(v___x_1703_) == 0)
{
lean_object* v_a_1704_; 
v_a_1704_ = lean_ctor_get(v___x_1703_, 0);
if (lean_obj_tag(v_a_1704_) == 0)
{
lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1714_; 
v_isSharedCheck_1714_ = !lean_is_exclusive(v___x_1703_);
if (v_isSharedCheck_1714_ == 0)
{
lean_object* v_unused_1715_; 
v_unused_1715_ = lean_ctor_get(v___x_1703_, 0);
lean_dec(v_unused_1715_);
v___x_1706_ = v___x_1703_;
v_isShared_1707_ = v_isSharedCheck_1714_;
goto v_resetjp_1705_;
}
else
{
lean_dec(v___x_1703_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1714_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1709_; 
if (v_isShared_1707_ == 0)
{
lean_ctor_set_tag(v___x_1706_, 1);
lean_ctor_set(v___x_1706_, 0, v_view_1696_);
v___x_1709_ = v___x_1706_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_view_1696_);
v___x_1709_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1710_ = l_Lean_rootNamespace;
v___x_1711_ = l_Lean_Name_append(v___x_1710_, v_n_u2081_1698_);
v___x_1712_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24(v_n_u2080_1687_, v_filter_1690_, v___x_1709_, v___x_1711_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
lean_dec(v_n_u2080_1687_);
return v___x_1712_;
}
}
}
else
{
lean_dec(v_n_u2081_1698_);
lean_dec_ref(v_view_1696_);
lean_dec_ref(v_filter_1690_);
lean_dec(v_n_u2080_1687_);
return v___x_1703_;
}
}
else
{
lean_dec(v_n_u2081_1698_);
lean_dec_ref(v_view_1696_);
lean_dec_ref(v_filter_1690_);
lean_dec(v_n_u2080_1687_);
return v___x_1703_;
}
}
}
else
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1726_, 0, v_view_1696_);
lean_inc(v_n_u2081_1698_);
lean_inc_ref(v___x_1726_);
lean_inc_ref(v_filter_1690_);
v___x_1727_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27(v_n_u2080_1687_, v_filter_1690_, v___x_1726_, v_n_u2081_1698_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
if (lean_obj_tag(v___x_1727_) == 0)
{
lean_object* v_a_1728_; 
v_a_1728_ = lean_ctor_get(v___x_1727_, 0);
if (lean_obj_tag(v_a_1728_) == 0)
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
lean_dec_ref_known(v___x_1727_, 1);
v___x_1729_ = l_Lean_rootNamespace;
v___x_1730_ = l_Lean_Name_append(v___x_1729_, v_n_u2081_1698_);
v___x_1731_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27(v_n_u2080_1687_, v_filter_1690_, v___x_1726_, v___x_1730_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
lean_dec(v_n_u2080_1687_);
return v___x_1731_;
}
else
{
lean_dec_ref_known(v___x_1726_, 1);
lean_dec(v_n_u2081_1698_);
lean_dec_ref(v_filter_1690_);
lean_dec(v_n_u2080_1687_);
return v___x_1727_;
}
}
else
{
lean_dec_ref_known(v___x_1726_, 1);
lean_dec(v_n_u2081_1698_);
lean_dec_ref(v_filter_1690_);
lean_dec(v_n_u2080_1687_);
return v___x_1727_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___boxed(lean_object* v_n_u2080_1732_, lean_object* v_fullNames_1733_, lean_object* v_allowHorizAliases_1734_, lean_object* v_filter_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_){
_start:
{
uint8_t v_fullNames_boxed_1741_; uint8_t v_allowHorizAliases_boxed_1742_; lean_object* v_res_1743_; 
v_fullNames_boxed_1741_ = lean_unbox(v_fullNames_1733_);
v_allowHorizAliases_boxed_1742_ = lean_unbox(v_allowHorizAliases_1734_);
v_res_1743_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14(v_n_u2080_1732_, v_fullNames_boxed_1741_, v_allowHorizAliases_boxed_1742_, v_filter_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_);
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1738_);
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
return v_res_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg(lean_object* v_opt_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v___x_1747_; uint8_t v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1747_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1745_);
v___x_1748_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_1747_, v_opt_1744_);
lean_dec_ref(v___x_1747_);
v___x_1749_ = lean_box(v___x_1748_);
v___x_1750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1749_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg___boxed(lean_object* v_opt_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg(v_opt_1751_, v___y_1752_);
lean_dec_ref(v___y_1752_);
lean_dec_ref(v_opt_1751_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46(lean_object* v_ref_1755_, lean_object* v_msgData_1756_, uint8_t v_severity_1757_, uint8_t v_isSilent_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; lean_object* v___y_1770_; uint8_t v___y_1771_; lean_object* v_toCold_1772_; lean_object* v___y_1773_; lean_object* v___y_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; lean_object* v___y_1805_; uint8_t v___y_1806_; uint8_t v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1829_; uint8_t v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1832_; uint8_t v___y_1833_; uint8_t v___y_1834_; lean_object* v___y_1835_; uint8_t v___y_1839_; uint8_t v___y_1840_; uint8_t v___x_1850_; uint8_t v___y_1852_; uint8_t v___x_1858_; 
v___x_1850_ = 2;
v___x_1858_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1757_, v___x_1850_);
if (v___x_1858_ == 0)
{
v___y_1852_ = v___x_1858_;
goto v___jp_1851_;
}
else
{
uint8_t v___x_1859_; 
lean_inc_ref(v_msgData_1756_);
v___x_1859_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1756_);
if (v___x_1859_ == 0)
{
v___y_1852_ = v___x_1859_;
goto v___jp_1851_;
}
else
{
lean_object* v___x_1860_; lean_object* v___x_1861_; 
lean_dec_ref(v_msgData_1756_);
v___x_1860_ = lean_box(0);
v___x_1861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1860_);
return v___x_1861_;
}
}
v___jp_1764_:
{
lean_object* v_currNamespace_1774_; lean_object* v_openDecls_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v_env_1780_; lean_object* v_nextMacroScope_1781_; lean_object* v_ngen_1782_; lean_object* v_auxDeclNGen_1783_; lean_object* v_traceState_1784_; lean_object* v_cache_1785_; lean_object* v_recordedDeps_1786_; lean_object* v_messages_1787_; lean_object* v_infoState_1788_; lean_object* v_snapshotTasks_1789_; lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1800_; 
v_currNamespace_1774_ = lean_ctor_get(v_toCold_1772_, 4);
v_openDecls_1775_ = lean_ctor_get(v_toCold_1772_, 5);
lean_inc(v_openDecls_1775_);
lean_inc(v_currNamespace_1774_);
v___x_1776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1776_, 0, v_currNamespace_1774_);
lean_ctor_set(v___x_1776_, 1, v_openDecls_1775_);
v___x_1777_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
lean_ctor_set(v___x_1777_, 1, v___y_1768_);
lean_inc_ref(v___y_1766_);
lean_inc_ref(v___y_1767_);
v___x_1778_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1778_, 0, v___y_1767_);
lean_ctor_set(v___x_1778_, 1, v___y_1770_);
lean_ctor_set(v___x_1778_, 2, v___y_1765_);
lean_ctor_set(v___x_1778_, 3, v___y_1766_);
lean_ctor_set(v___x_1778_, 4, v___x_1777_);
lean_ctor_set_uint8(v___x_1778_, sizeof(void*)*5, v___y_1769_);
lean_ctor_set_uint8(v___x_1778_, sizeof(void*)*5 + 1, v___y_1771_);
lean_ctor_set_uint8(v___x_1778_, sizeof(void*)*5 + 2, v_isSilent_1758_);
v___x_1779_ = lean_st_ref_take(v___y_1773_);
v_env_1780_ = lean_ctor_get(v___x_1779_, 0);
v_nextMacroScope_1781_ = lean_ctor_get(v___x_1779_, 1);
v_ngen_1782_ = lean_ctor_get(v___x_1779_, 2);
v_auxDeclNGen_1783_ = lean_ctor_get(v___x_1779_, 3);
v_traceState_1784_ = lean_ctor_get(v___x_1779_, 4);
v_cache_1785_ = lean_ctor_get(v___x_1779_, 5);
v_recordedDeps_1786_ = lean_ctor_get(v___x_1779_, 6);
v_messages_1787_ = lean_ctor_get(v___x_1779_, 7);
v_infoState_1788_ = lean_ctor_get(v___x_1779_, 8);
v_snapshotTasks_1789_ = lean_ctor_get(v___x_1779_, 9);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1779_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1791_ = v___x_1779_;
v_isShared_1792_ = v_isSharedCheck_1800_;
goto v_resetjp_1790_;
}
else
{
lean_inc(v_snapshotTasks_1789_);
lean_inc(v_infoState_1788_);
lean_inc(v_messages_1787_);
lean_inc(v_recordedDeps_1786_);
lean_inc(v_cache_1785_);
lean_inc(v_traceState_1784_);
lean_inc(v_auxDeclNGen_1783_);
lean_inc(v_ngen_1782_);
lean_inc(v_nextMacroScope_1781_);
lean_inc(v_env_1780_);
lean_dec(v___x_1779_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1800_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1796_; 
v___x_1793_ = lean_box(0);
v___x_1794_ = l_Lean_MessageLog_add(v___x_1778_, v_messages_1787_);
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 7, v___x_1794_);
v___x_1796_ = v___x_1791_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v_env_1780_);
lean_ctor_set(v_reuseFailAlloc_1799_, 1, v_nextMacroScope_1781_);
lean_ctor_set(v_reuseFailAlloc_1799_, 2, v_ngen_1782_);
lean_ctor_set(v_reuseFailAlloc_1799_, 3, v_auxDeclNGen_1783_);
lean_ctor_set(v_reuseFailAlloc_1799_, 4, v_traceState_1784_);
lean_ctor_set(v_reuseFailAlloc_1799_, 5, v_cache_1785_);
lean_ctor_set(v_reuseFailAlloc_1799_, 6, v_recordedDeps_1786_);
lean_ctor_set(v_reuseFailAlloc_1799_, 7, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1799_, 8, v_infoState_1788_);
lean_ctor_set(v_reuseFailAlloc_1799_, 9, v_snapshotTasks_1789_);
v___x_1796_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = lean_st_ref_put(v___y_1773_, v___x_1796_);
v___x_1798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1793_);
return v___x_1798_;
}
}
}
v___jp_1801_:
{
lean_object* v_fileName_1810_; lean_object* v_fileMap_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v_a_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1827_; 
v_fileName_1810_ = lean_ctor_get(v___y_1805_, 0);
v_fileMap_1811_ = lean_ctor_get(v___y_1805_, 1);
v___x_1812_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1756_);
v___x_1813_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46_spec__49(v___x_1812_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
v_a_1814_ = lean_ctor_get(v___x_1813_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1813_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1816_ = v___x_1813_;
v_isShared_1817_ = v_isSharedCheck_1827_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_a_1814_);
lean_dec(v___x_1813_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1827_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
lean_inc_ref_n(v_fileMap_1811_, 2);
v___x_1818_ = l_Lean_FileMap_toPosition(v_fileMap_1811_, v___y_1808_);
lean_dec(v___y_1808_);
v___x_1819_ = l_Lean_FileMap_toPosition(v_fileMap_1811_, v___y_1809_);
lean_dec(v___y_1809_);
v___x_1820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
v___x_1821_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___closed__0));
if (v___y_1804_ == 0)
{
lean_del_object(v___x_1816_);
lean_dec_ref(v___y_1802_);
v___y_1765_ = v___x_1820_;
v___y_1766_ = v___x_1821_;
v___y_1767_ = v_fileName_1810_;
v___y_1768_ = v_a_1814_;
v___y_1769_ = v___y_1806_;
v___y_1770_ = v___x_1818_;
v___y_1771_ = v___y_1807_;
v_toCold_1772_ = v___y_1803_;
v___y_1773_ = v___y_1762_;
goto v___jp_1764_;
}
else
{
uint8_t v___x_1822_; 
lean_inc(v_a_1814_);
v___x_1822_ = l_Lean_MessageData_hasTag(v___y_1802_, v_a_1814_);
if (v___x_1822_ == 0)
{
lean_object* v___x_1823_; lean_object* v___x_1825_; 
lean_dec_ref_known(v___x_1820_, 1);
lean_dec_ref(v___x_1818_);
lean_dec(v_a_1814_);
v___x_1823_ = lean_box(0);
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 0, v___x_1823_);
v___x_1825_ = v___x_1816_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1823_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
else
{
lean_del_object(v___x_1816_);
v___y_1765_ = v___x_1820_;
v___y_1766_ = v___x_1821_;
v___y_1767_ = v_fileName_1810_;
v___y_1768_ = v_a_1814_;
v___y_1769_ = v___y_1806_;
v___y_1770_ = v___x_1818_;
v___y_1771_ = v___y_1807_;
v_toCold_1772_ = v___y_1803_;
v___y_1773_ = v___y_1762_;
goto v___jp_1764_;
}
}
}
}
v___jp_1828_:
{
lean_object* v___x_1836_; 
v___x_1836_ = l_Lean_Syntax_getTailPos_x3f(v___y_1832_, v___y_1833_);
lean_dec(v___y_1832_);
if (lean_obj_tag(v___x_1836_) == 0)
{
lean_inc(v___y_1835_);
v___y_1802_ = v___y_1829_;
v___y_1803_ = v___y_1831_;
v___y_1804_ = v___y_1830_;
v___y_1805_ = v___y_1831_;
v___y_1806_ = v___y_1833_;
v___y_1807_ = v___y_1834_;
v___y_1808_ = v___y_1835_;
v___y_1809_ = v___y_1835_;
goto v___jp_1801_;
}
else
{
lean_object* v_val_1837_; 
v_val_1837_ = lean_ctor_get(v___x_1836_, 0);
lean_inc(v_val_1837_);
lean_dec_ref_known(v___x_1836_, 1);
v___y_1802_ = v___y_1829_;
v___y_1803_ = v___y_1831_;
v___y_1804_ = v___y_1830_;
v___y_1805_ = v___y_1831_;
v___y_1806_ = v___y_1833_;
v___y_1807_ = v___y_1834_;
v___y_1808_ = v___y_1835_;
v___y_1809_ = v_val_1837_;
goto v___jp_1801_;
}
}
v___jp_1838_:
{
lean_object* v_toCold_1841_; lean_object* v_ref_1842_; uint8_t v_suppressElabErrors_1843_; lean_object* v___x_1844_; lean_object* v___f_1845_; lean_object* v_ref_1846_; lean_object* v___x_1847_; 
v_toCold_1841_ = lean_ctor_get(v___y_1761_, 0);
v_ref_1842_ = lean_ctor_get(v___y_1761_, 2);
v_suppressElabErrors_1843_ = lean_ctor_get_uint8(v___y_1761_, sizeof(void*)*3 + 2);
v___x_1844_ = lean_box(v_suppressElabErrors_1843_);
v___f_1845_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__5___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1845_, 0, v___x_1844_);
v_ref_1846_ = l_Lean_replaceRef(v_ref_1755_, v_ref_1842_);
v___x_1847_ = l_Lean_Syntax_getPos_x3f(v_ref_1846_, v___y_1839_);
if (lean_obj_tag(v___x_1847_) == 0)
{
lean_object* v___x_1848_; 
v___x_1848_ = lean_unsigned_to_nat(0u);
v___y_1829_ = v___f_1845_;
v___y_1830_ = v_suppressElabErrors_1843_;
v___y_1831_ = v_toCold_1841_;
v___y_1832_ = v_ref_1846_;
v___y_1833_ = v___y_1839_;
v___y_1834_ = v___y_1840_;
v___y_1835_ = v___x_1848_;
goto v___jp_1828_;
}
else
{
lean_object* v_val_1849_; 
v_val_1849_ = lean_ctor_get(v___x_1847_, 0);
lean_inc(v_val_1849_);
lean_dec_ref_known(v___x_1847_, 1);
v___y_1829_ = v___f_1845_;
v___y_1830_ = v_suppressElabErrors_1843_;
v___y_1831_ = v_toCold_1841_;
v___y_1832_ = v_ref_1846_;
v___y_1833_ = v___y_1839_;
v___y_1834_ = v___y_1840_;
v___y_1835_ = v_val_1849_;
goto v___jp_1828_;
}
}
v___jp_1851_:
{
uint8_t v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = 1;
v___x_1854_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1757_, v___x_1853_);
if (v___x_1854_ == 0)
{
v___y_1839_ = v___y_1852_;
v___y_1840_ = v_severity_1757_;
goto v___jp_1838_;
}
else
{
lean_object* v___x_1855_; lean_object* v___x_1856_; uint8_t v___x_1857_; 
v___x_1855_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1761_);
v___x_1856_ = l_Lean_warningAsError;
v___x_1857_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_1855_, v___x_1856_);
lean_dec_ref(v___x_1855_);
if (v___x_1857_ == 0)
{
v___y_1839_ = v___y_1852_;
v___y_1840_ = v_severity_1757_;
goto v___jp_1838_;
}
else
{
v___y_1839_ = v___y_1852_;
v___y_1840_ = v___x_1850_;
goto v___jp_1838_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46___boxed(lean_object* v_ref_1862_, lean_object* v_msgData_1863_, lean_object* v_severity_1864_, lean_object* v_isSilent_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
uint8_t v_severity_boxed_1871_; uint8_t v_isSilent_boxed_1872_; lean_object* v_res_1873_; 
v_severity_boxed_1871_ = lean_unbox(v_severity_1864_);
v_isSilent_boxed_1872_ = lean_unbox(v_isSilent_1865_);
v_res_1873_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46(v_ref_1862_, v_msgData_1863_, v_severity_boxed_1871_, v_isSilent_boxed_1872_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v_ref_1862_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44(lean_object* v_msgData_1874_, uint8_t v_severity_1875_, uint8_t v_isSilent_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_){
_start:
{
lean_object* v_ref_1882_; lean_object* v___x_1883_; 
v_ref_1882_ = lean_ctor_get(v___y_1879_, 2);
v___x_1883_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44_spec__46(v_ref_1882_, v_msgData_1874_, v_severity_1875_, v_isSilent_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44___boxed(lean_object* v_msgData_1884_, lean_object* v_severity_1885_, lean_object* v_isSilent_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
uint8_t v_severity_boxed_1892_; uint8_t v_isSilent_boxed_1893_; lean_object* v_res_1894_; 
v_severity_boxed_1892_ = lean_unbox(v_severity_1885_);
v_isSilent_boxed_1893_ = lean_unbox(v_isSilent_1886_);
v_res_1894_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44(v_msgData_1884_, v_severity_boxed_1892_, v_isSilent_boxed_1893_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
return v_res_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40(lean_object* v_msgData_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_){
_start:
{
uint8_t v___x_1901_; uint8_t v___x_1902_; lean_object* v___x_1903_; 
v___x_1901_ = 1;
v___x_1902_ = 0;
v___x_1903_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40_spec__44(v_msgData_1895_, v___x_1901_, v___x_1902_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_);
return v___x_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40___boxed(lean_object* v_msgData_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40(v_msgData_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1905_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34(lean_object* v_id_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v___x_1917_; lean_object* v_env_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1940_; 
v___x_1917_ = lean_st_ref_get(v___y_1915_);
v_env_1918_ = lean_ctor_get(v___x_1917_, 0);
lean_inc_ref(v_env_1918_);
lean_dec(v___x_1917_);
v___x_1919_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1920_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg(v___x_1919_, v___y_1914_);
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1940_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1940_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
uint8_t v_isExporting_1930_; 
v_isExporting_1930_ = lean_ctor_get_uint8(v_env_1918_, sizeof(void*)*13);
lean_dec_ref(v_env_1918_);
if (v_isExporting_1930_ == 0)
{
lean_dec(v_a_1921_);
lean_dec(v_id_1911_);
goto v___jp_1925_;
}
else
{
uint8_t v___x_1931_; 
v___x_1931_ = l_Lean_isPrivateName(v_id_1911_);
if (v___x_1931_ == 0)
{
lean_dec(v_a_1921_);
lean_dec(v_id_1911_);
goto v___jp_1925_;
}
else
{
uint8_t v___x_1932_; 
v___x_1932_ = lean_unbox(v_a_1921_);
lean_dec(v_a_1921_);
if (v___x_1932_ == 0)
{
lean_dec(v_id_1911_);
goto v___jp_1925_;
}
else
{
lean_object* v___x_1933_; uint8_t v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; 
lean_del_object(v___x_1923_);
v___x_1933_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__1);
v___x_1934_ = 0;
v___x_1935_ = l_Lean_MessageData_ofConstName(v_id_1911_, v___x_1934_);
v___x_1936_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1933_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
v___x_1937_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42___closed__3);
v___x_1938_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1936_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40(v___x_1938_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
return v___x_1939_;
}
}
}
v___jp_1925_:
{
lean_object* v___x_1926_; lean_object* v___x_1928_; 
v___x_1926_ = lean_box(0);
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v___x_1926_);
v___x_1928_ = v___x_1923_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v___x_1926_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34___boxed(lean_object* v_id_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_){
_start:
{
lean_object* v_res_1947_; 
v_res_1947_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34(v_id_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_);
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec(v___y_1943_);
lean_dec_ref(v___y_1942_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28(lean_object* v_id_1948_, uint8_t v_enableLog_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v___x_1955_; lean_object* v_toCold_1956_; lean_object* v_env_1957_; lean_object* v_currNamespace_1958_; lean_object* v_openDecls_1959_; lean_object* v___x_1960_; lean_object* v_res_1961_; lean_object* v___x_1962_; 
v___x_1955_ = lean_st_ref_get(v___y_1953_);
v_toCold_1956_ = lean_ctor_get(v___y_1952_, 0);
v_env_1957_ = lean_ctor_get(v___x_1955_, 0);
lean_inc_ref(v_env_1957_);
lean_dec(v___x_1955_);
v_currNamespace_1958_ = lean_ctor_get(v_toCold_1956_, 4);
v_openDecls_1959_ = lean_ctor_get(v_toCold_1956_, 5);
v___x_1960_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1952_);
lean_inc(v_openDecls_1959_);
lean_inc(v_currNamespace_1958_);
v_res_1961_ = l_Lean_ResolveName_resolveGlobalName(v_env_1957_, v___x_1960_, v_currNamespace_1958_, v_openDecls_1959_, v_id_1948_);
lean_dec_ref(v___x_1960_);
v___x_1962_ = lean_st_ref_get(v___y_1953_);
if (v_enableLog_1949_ == 0)
{
lean_object* v___x_1963_; 
lean_dec(v___x_1962_);
v___x_1963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1963_, 0, v_res_1961_);
return v___x_1963_;
}
else
{
lean_object* v_env_1964_; uint8_t v_isExporting_1965_; 
v_env_1964_ = lean_ctor_get(v___x_1962_, 0);
lean_inc_ref(v_env_1964_);
lean_dec(v___x_1962_);
v_isExporting_1965_ = lean_ctor_get_uint8(v_env_1964_, sizeof(void*)*13);
lean_dec_ref(v_env_1964_);
if (v_isExporting_1965_ == 0)
{
lean_object* v___x_1966_; 
v___x_1966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1966_, 0, v_res_1961_);
return v___x_1966_;
}
else
{
lean_object* v___x_1967_; 
v___x_1967_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__33(v_res_1961_);
if (lean_obj_tag(v___x_1967_) == 1)
{
lean_object* v_val_1968_; lean_object* v_fst_1969_; lean_object* v___x_1970_; 
v_val_1968_ = lean_ctor_get(v___x_1967_, 0);
lean_inc(v_val_1968_);
lean_dec_ref_known(v___x_1967_, 1);
v_fst_1969_ = lean_ctor_get(v_val_1968_, 0);
lean_inc(v_fst_1969_);
lean_dec(v_val_1968_);
v___x_1970_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34(v_fst_1969_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_);
if (lean_obj_tag(v___x_1970_) == 0)
{
lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1977_; 
v_isSharedCheck_1977_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_1977_ == 0)
{
lean_object* v_unused_1978_; 
v_unused_1978_ = lean_ctor_get(v___x_1970_, 0);
lean_dec(v_unused_1978_);
v___x_1972_ = v___x_1970_;
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
else
{
lean_dec(v___x_1970_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1975_; 
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 0, v_res_1961_);
v___x_1975_ = v___x_1972_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v_res_1961_);
v___x_1975_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
return v___x_1975_;
}
}
}
else
{
lean_object* v_a_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1986_; 
lean_dec(v_res_1961_);
v_a_1979_ = lean_ctor_get(v___x_1970_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1981_ = v___x_1970_;
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_a_1979_);
lean_dec(v___x_1970_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1984_; 
if (v_isShared_1982_ == 0)
{
v___x_1984_ = v___x_1981_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_a_1979_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
else
{
lean_object* v___x_1987_; 
lean_dec(v___x_1967_);
v___x_1987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1987_, 0, v_res_1961_);
return v___x_1987_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28___boxed(lean_object* v_id_1988_, lean_object* v_enableLog_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_){
_start:
{
uint8_t v_enableLog_boxed_1995_; lean_object* v_res_1996_; 
v_enableLog_boxed_1995_ = lean_unbox(v_enableLog_1989_);
v_res_1996_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28(v_id_1988_, v_enableLog_boxed_1995_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_);
lean_dec(v___y_1993_);
lean_dec_ref(v___y_1992_);
lean_dec(v___y_1991_);
lean_dec_ref(v___y_1990_);
return v_res_1996_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__29(lean_object* v_snd_1997_, lean_object* v_x_1998_){
_start:
{
if (lean_obj_tag(v_x_1998_) == 0)
{
uint8_t v___x_1999_; 
v___x_1999_ = 0;
return v___x_1999_;
}
else
{
lean_object* v_head_2000_; lean_object* v_tail_2001_; lean_object* v_snd_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; uint8_t v___x_2005_; 
v_head_2000_ = lean_ctor_get(v_x_1998_, 0);
v_tail_2001_ = lean_ctor_get(v_x_1998_, 1);
v_snd_2002_ = lean_ctor_get(v_head_2000_, 1);
v___x_2003_ = l_List_lengthTR___redArg(v_snd_2002_);
v___x_2004_ = l_List_lengthTR___redArg(v_snd_1997_);
v___x_2005_ = lean_nat_dec_lt(v___x_2003_, v___x_2004_);
lean_dec(v___x_2004_);
lean_dec(v___x_2003_);
if (v___x_2005_ == 0)
{
v_x_1998_ = v_tail_2001_;
goto _start;
}
else
{
return v___x_2005_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__29___boxed(lean_object* v_snd_2007_, lean_object* v_x_2008_){
_start:
{
uint8_t v_res_2009_; lean_object* v_r_2010_; 
v_res_2009_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__29(v_snd_2007_, v_x_2008_);
lean_dec(v_x_2008_);
lean_dec(v_snd_2007_);
v_r_2010_ = lean_box(v_res_2009_);
return v_r_2010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22(lean_object* v_view_2011_, lean_object* v_findLocalDecl_x3f_2012_, lean_object* v_n_2013_, lean_object* v_projs_2014_, lean_object* v_auxDecl_x3f_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v_auxDecl_x3f_2029_; lean_object* v_imported_2060_; lean_object* v_ctx_2061_; lean_object* v_scopes_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v_imported_2060_ = lean_ctor_get(v_view_2011_, 1);
v_ctx_2061_ = lean_ctor_get(v_view_2011_, 2);
v_scopes_2062_ = lean_ctor_get(v_view_2011_, 3);
lean_inc(v_scopes_2062_);
lean_inc(v_ctx_2061_);
lean_inc(v_imported_2060_);
lean_inc(v_n_2013_);
v___x_2063_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2063_, 0, v_n_2013_);
lean_ctor_set(v___x_2063_, 1, v_imported_2060_);
lean_ctor_set(v___x_2063_, 2, v_ctx_2061_);
lean_ctor_set(v___x_2063_, 3, v_scopes_2062_);
lean_inc_ref(v_findLocalDecl_x3f_2012_);
v___x_2064_ = lean_apply_1(v_findLocalDecl_x3f_2012_, v___x_2063_);
if (lean_obj_tag(v___x_2064_) == 1)
{
lean_object* v_val_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2080_; 
v_val_2065_ = lean_ctor_get(v___x_2064_, 0);
v_isSharedCheck_2080_ = !lean_is_exclusive(v___x_2064_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_2067_ = v___x_2064_;
v_isShared_2068_ = v_isSharedCheck_2080_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_val_2065_);
lean_dec(v___x_2064_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2080_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
uint8_t v___x_2069_; 
v___x_2069_ = l_Lean_LocalDecl_isAuxDecl(v_val_2065_);
if (v___x_2069_ == 0)
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2073_; 
lean_dec(v_auxDecl_x3f_2015_);
lean_dec(v_n_2013_);
lean_dec_ref(v_findLocalDecl_x3f_2012_);
lean_dec_ref(v_view_2011_);
v___x_2070_ = l_Lean_LocalDecl_toExpr(v_val_2065_);
v___x_2071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2070_);
lean_ctor_set(v___x_2071_, 1, v_projs_2014_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 0, v___x_2071_);
v___x_2073_ = v___x_2067_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2071_);
v___x_2073_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2074_; 
v___x_2074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
return v___x_2074_;
}
}
else
{
if (lean_obj_tag(v_auxDecl_x3f_2015_) == 0)
{
lean_object* v___x_2076_; lean_object* v___x_2078_; 
lean_inc(v_projs_2014_);
v___x_2076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2076_, 0, v_val_2065_);
lean_ctor_set(v___x_2076_, 1, v_projs_2014_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 0, v___x_2076_);
v___x_2078_ = v___x_2067_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2076_);
v___x_2078_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
v_auxDecl_x3f_2029_ = v___x_2078_;
goto v___jp_2028_;
}
}
else
{
lean_del_object(v___x_2067_);
lean_dec(v_val_2065_);
v_auxDecl_x3f_2029_ = v_auxDecl_x3f_2015_;
goto v___jp_2028_;
}
}
}
}
else
{
lean_dec(v___x_2064_);
v_auxDecl_x3f_2029_ = v_auxDecl_x3f_2015_;
goto v___jp_2028_;
}
v___jp_2021_:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2024_ = l_Lean_LocalDecl_toExpr(v___y_2022_);
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2024_);
lean_ctor_set(v___x_2025_, 1, v___y_2023_);
v___x_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2025_);
v___x_2027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2026_);
return v___x_2027_;
}
v___jp_2028_:
{
if (lean_obj_tag(v_n_2013_) == 1)
{
lean_object* v_pre_2030_; lean_object* v_str_2031_; lean_object* v___x_2032_; 
v_pre_2030_ = lean_ctor_get(v_n_2013_, 0);
lean_inc(v_pre_2030_);
v_str_2031_ = lean_ctor_get(v_n_2013_, 1);
lean_inc_ref(v_str_2031_);
lean_dec_ref_known(v_n_2013_, 2);
v___x_2032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2032_, 0, v_str_2031_);
lean_ctor_set(v___x_2032_, 1, v_projs_2014_);
v_n_2013_ = v_pre_2030_;
v_projs_2014_ = v___x_2032_;
v_auxDecl_x3f_2015_ = v_auxDecl_x3f_2029_;
goto _start;
}
else
{
lean_dec(v_projs_2014_);
lean_dec(v_n_2013_);
lean_dec_ref(v_findLocalDecl_x3f_2012_);
if (lean_obj_tag(v_auxDecl_x3f_2029_) == 1)
{
lean_object* v_val_2034_; lean_object* v_fst_2035_; lean_object* v_snd_2036_; uint8_t v___x_2037_; 
v_val_2034_ = lean_ctor_get(v_auxDecl_x3f_2029_, 0);
lean_inc(v_val_2034_);
lean_dec_ref_known(v_auxDecl_x3f_2029_, 1);
v_fst_2035_ = lean_ctor_get(v_val_2034_, 0);
lean_inc(v_fst_2035_);
v_snd_2036_ = lean_ctor_get(v_val_2034_, 1);
lean_inc(v_snd_2036_);
lean_dec(v_val_2034_);
v___x_2037_ = l_List_isEmpty___redArg(v_snd_2036_);
if (v___x_2037_ == 0)
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2038_ = l_Lean_MacroScopesView_review(v_view_2011_);
v___x_2039_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28(v___x_2038_, v___x_2037_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
if (lean_obj_tag(v___x_2039_) == 0)
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2049_; 
v_a_2040_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2042_ = v___x_2039_;
v_isShared_2043_ = v_isSharedCheck_2049_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_2039_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2049_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
uint8_t v___x_2044_; 
v___x_2044_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__29(v_snd_2036_, v_a_2040_);
lean_dec(v_a_2040_);
if (v___x_2044_ == 0)
{
lean_del_object(v___x_2042_);
v___y_2022_ = v_fst_2035_;
v___y_2023_ = v_snd_2036_;
goto v___jp_2021_;
}
else
{
lean_object* v___x_2045_; lean_object* v___x_2047_; 
lean_dec(v_snd_2036_);
lean_dec(v_fst_2035_);
v___x_2045_ = lean_box(0);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 0, v___x_2045_);
v___x_2047_ = v___x_2042_;
goto v_reusejp_2046_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v___x_2045_);
v___x_2047_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2046_;
}
v_reusejp_2046_:
{
return v___x_2047_;
}
}
}
}
else
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2057_; 
lean_dec(v_snd_2036_);
lean_dec(v_fst_2035_);
v_a_2050_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2052_ = v___x_2039_;
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___x_2039_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2055_; 
if (v_isShared_2053_ == 0)
{
v___x_2055_ = v___x_2052_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_a_2050_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
}
else
{
lean_dec_ref(v_view_2011_);
v___y_2022_ = v_fst_2035_;
v___y_2023_ = v_snd_2036_;
goto v___jp_2021_;
}
}
else
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
lean_dec(v_auxDecl_x3f_2029_);
lean_dec_ref(v_view_2011_);
v___x_2058_ = lean_box(0);
v___x_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
return v___x_2059_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22___boxed(lean_object* v_view_2081_, lean_object* v_findLocalDecl_x3f_2082_, lean_object* v_n_2083_, lean_object* v_projs_2084_, lean_object* v_auxDecl_x3f_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_){
_start:
{
lean_object* v_res_2091_; 
v_res_2091_ = l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22(v_view_2081_, v_findLocalDecl_x3f_2082_, v_n_2083_, v_projs_2084_, v_auxDecl_x3f_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0(lean_object* v_localDecl_2092_, lean_object* v_givenName_2093_){
_start:
{
lean_object* v___x_2094_; uint8_t v___x_2095_; 
v___x_2094_ = l_Lean_LocalDecl_userName(v_localDecl_2092_);
v___x_2095_ = lean_name_eq(v___x_2094_, v_givenName_2093_);
lean_dec(v___x_2094_);
if (v___x_2095_ == 0)
{
lean_object* v___x_2096_; 
lean_dec_ref(v_localDecl_2092_);
v___x_2096_ = lean_box(0);
return v___x_2096_;
}
else
{
lean_object* v___x_2097_; 
v___x_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2097_, 0, v_localDecl_2092_);
return v___x_2097_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0___boxed(lean_object* v_localDecl_2098_, lean_object* v_givenName_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0(v_localDecl_2098_, v_givenName_2099_);
lean_dec(v_givenName_2099_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg(lean_object* v_t_2101_, lean_object* v_k_2102_){
_start:
{
if (lean_obj_tag(v_t_2101_) == 0)
{
lean_object* v_k_2103_; lean_object* v_v_2104_; lean_object* v_l_2105_; lean_object* v_r_2106_; uint8_t v___x_2107_; 
v_k_2103_ = lean_ctor_get(v_t_2101_, 1);
v_v_2104_ = lean_ctor_get(v_t_2101_, 2);
v_l_2105_ = lean_ctor_get(v_t_2101_, 3);
v_r_2106_ = lean_ctor_get(v_t_2101_, 4);
v___x_2107_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2102_, v_k_2103_);
switch(v___x_2107_)
{
case 0:
{
v_t_2101_ = v_l_2105_;
goto _start;
}
case 1:
{
lean_object* v___x_2109_; 
lean_inc(v_v_2104_);
v___x_2109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2109_, 0, v_v_2104_);
return v___x_2109_;
}
default: 
{
v_t_2101_ = v_r_2106_;
goto _start;
}
}
}
else
{
lean_object* v___x_2111_; 
v___x_2111_ = lean_box(0);
return v___x_2111_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg___boxed(lean_object* v_t_2112_, lean_object* v_k_2113_){
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg(v_t_2112_, v_k_2113_);
lean_dec(v_k_2113_);
lean_dec(v_t_2112_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg(lean_object* v_givenName_2115_, lean_object* v_auxDeclToFullName_2116_, lean_object* v___x_2117_, lean_object* v_givenNameView_2118_, lean_object* v_as_2119_, lean_object* v_i_2120_){
_start:
{
lean_object* v_zero_2121_; uint8_t v_isZero_2122_; 
v_zero_2121_ = lean_unsigned_to_nat(0u);
v_isZero_2122_ = lean_nat_dec_eq(v_i_2120_, v_zero_2121_);
if (v_isZero_2122_ == 1)
{
lean_object* v___x_2123_; 
lean_dec(v_i_2120_);
lean_dec_ref(v_givenNameView_2118_);
lean_dec(v___x_2117_);
v___x_2123_ = lean_box(0);
return v___x_2123_;
}
else
{
lean_object* v_one_2124_; lean_object* v_n_2125_; lean_object* v___y_2127_; lean_object* v___x_2129_; 
v_one_2124_ = lean_unsigned_to_nat(1u);
v_n_2125_ = lean_nat_sub(v_i_2120_, v_one_2124_);
lean_dec(v_i_2120_);
v___x_2129_ = lean_array_fget_borrowed(v_as_2119_, v_n_2125_);
if (lean_obj_tag(v___x_2129_) == 0)
{
v_i_2120_ = v_n_2125_;
goto _start;
}
else
{
lean_object* v_val_2131_; uint8_t v___x_2132_; 
v_val_2131_ = lean_ctor_get(v___x_2129_, 0);
v___x_2132_ = l_Lean_LocalDecl_isAuxDecl(v_val_2131_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2133_; 
lean_inc(v_val_2131_);
v___x_2133_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0(v_val_2131_, v_givenName_2115_);
v___y_2127_ = v___x_2133_;
goto v___jp_2126_;
}
else
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2134_ = l_Lean_LocalDecl_fvarId(v_val_2131_);
v___x_2135_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg(v_auxDeclToFullName_2116_, v___x_2134_);
lean_dec(v___x_2134_);
if (lean_obj_tag(v___x_2135_) == 1)
{
lean_object* v_val_2136_; lean_object* v_fullDeclView_2137_; lean_object* v_name_2138_; lean_object* v_imported_2139_; lean_object* v_ctx_2140_; lean_object* v_scopes_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2161_; 
v_val_2136_ = lean_ctor_get(v___x_2135_, 0);
lean_inc(v_val_2136_);
lean_dec_ref_known(v___x_2135_, 1);
v_fullDeclView_2137_ = l_Lean_extractMacroScopes(v_val_2136_);
v_name_2138_ = lean_ctor_get(v_fullDeclView_2137_, 0);
v_imported_2139_ = lean_ctor_get(v_fullDeclView_2137_, 1);
v_ctx_2140_ = lean_ctor_get(v_fullDeclView_2137_, 2);
v_scopes_2141_ = lean_ctor_get(v_fullDeclView_2137_, 3);
v_isSharedCheck_2161_ = !lean_is_exclusive(v_fullDeclView_2137_);
if (v_isSharedCheck_2161_ == 0)
{
v___x_2143_ = v_fullDeclView_2137_;
v_isShared_2144_ = v_isSharedCheck_2161_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_scopes_2141_);
lean_inc(v_ctx_2140_);
lean_inc(v_imported_2139_);
lean_inc(v_name_2138_);
lean_dec(v_fullDeclView_2137_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2161_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___y_2146_; lean_object* v___x_2159_; 
lean_inc(v_name_2138_);
v___x_2159_ = l_Lean_privateToUserName_x3f(v_name_2138_);
if (lean_obj_tag(v___x_2159_) == 0)
{
v___y_2146_ = v_name_2138_;
goto v___jp_2145_;
}
else
{
lean_object* v_val_2160_; 
lean_dec(v_name_2138_);
v_val_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_val_2160_);
lean_dec_ref_known(v___x_2159_, 1);
v___y_2146_ = v_val_2160_;
goto v___jp_2145_;
}
v___jp_2145_:
{
lean_object* v_fullDeclView_2148_; 
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 0, v___y_2146_);
v_fullDeclView_2148_ = v___x_2143_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___y_2146_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_imported_2139_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v_ctx_2140_);
lean_ctor_set(v_reuseFailAlloc_2158_, 3, v_scopes_2141_);
v_fullDeclView_2148_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
lean_object* v_fullDeclName_2149_; uint8_t v___x_2150_; 
lean_inc_ref(v_fullDeclView_2148_);
v_fullDeclName_2149_ = l_Lean_MacroScopesView_review(v_fullDeclView_2148_);
v___x_2150_ = l_Lean_Name_isPrefixOf(v___x_2117_, v_fullDeclName_2149_);
if (v___x_2150_ == 0)
{
lean_object* v___x_2151_; 
lean_dec_ref(v_fullDeclView_2148_);
lean_inc(v___x_2117_);
lean_inc_ref(v_givenNameView_2118_);
lean_inc(v_val_2131_);
v___x_2151_ = l___private_Lean_ResolveName_0__Lean_resolveLocalName_go(v_val_2131_, v_givenNameView_2118_, v_fullDeclName_2149_, v___x_2117_);
lean_dec(v_fullDeclName_2149_);
v___y_2127_ = v___x_2151_;
goto v___jp_2126_;
}
else
{
lean_object* v___x_2152_; lean_object* v_localDeclNameView_2153_; uint8_t v___x_2154_; 
lean_dec(v_fullDeclName_2149_);
v___x_2152_ = l_Lean_LocalDecl_userName(v_val_2131_);
v_localDeclNameView_2153_ = l_Lean_extractMacroScopes(v___x_2152_);
v___x_2154_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_2153_, v_givenNameView_2118_);
lean_dec_ref(v_localDeclNameView_2153_);
if (v___x_2154_ == 0)
{
lean_dec_ref(v_fullDeclView_2148_);
v_i_2120_ = v_n_2125_;
goto _start;
}
else
{
uint8_t v___x_2156_; 
v___x_2156_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_2118_, v_fullDeclView_2148_);
lean_dec_ref(v_fullDeclView_2148_);
if (v___x_2156_ == 0)
{
v_i_2120_ = v_n_2125_;
goto _start;
}
else
{
lean_dec(v_n_2125_);
lean_dec_ref(v_givenNameView_2118_);
lean_dec(v___x_2117_);
lean_inc_ref(v___x_2129_);
return v___x_2129_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2162_; 
lean_dec(v___x_2135_);
lean_inc(v_val_2131_);
v___x_2162_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___lam__0(v_val_2131_, v_givenName_2115_);
v___y_2127_ = v___x_2162_;
goto v___jp_2126_;
}
}
}
v___jp_2126_:
{
if (lean_obj_tag(v___y_2127_) == 0)
{
v_i_2120_ = v_n_2125_;
goto _start;
}
else
{
lean_dec(v_n_2125_);
lean_dec_ref(v_givenNameView_2118_);
lean_dec(v___x_2117_);
return v___y_2127_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg___boxed(lean_object* v_givenName_2163_, lean_object* v_auxDeclToFullName_2164_, lean_object* v___x_2165_, lean_object* v_givenNameView_2166_, lean_object* v_as_2167_, lean_object* v_i_2168_){
_start:
{
lean_object* v_res_2169_; 
v_res_2169_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg(v_givenName_2163_, v_auxDeclToFullName_2164_, v___x_2165_, v_givenNameView_2166_, v_as_2167_, v_i_2168_);
lean_dec_ref(v_as_2167_);
lean_dec(v_auxDeclToFullName_2164_);
lean_dec(v_givenName_2163_);
return v_res_2169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg(lean_object* v_givenName_2170_, lean_object* v_auxDeclToFullName_2171_, lean_object* v___x_2172_, lean_object* v_givenNameView_2173_, lean_object* v_as_2174_, lean_object* v_i_2175_){
_start:
{
lean_object* v_zero_2176_; uint8_t v_isZero_2177_; 
v_zero_2176_ = lean_unsigned_to_nat(0u);
v_isZero_2177_ = lean_nat_dec_eq(v_i_2175_, v_zero_2176_);
if (v_isZero_2177_ == 1)
{
lean_object* v___x_2178_; 
lean_dec(v_i_2175_);
lean_dec_ref(v_givenNameView_2173_);
lean_dec(v___x_2172_);
v___x_2178_ = lean_box(0);
return v___x_2178_;
}
else
{
lean_object* v_one_2179_; lean_object* v_n_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v_one_2179_ = lean_unsigned_to_nat(1u);
v_n_2180_ = lean_nat_sub(v_i_2175_, v_one_2179_);
lean_dec(v_i_2175_);
v___x_2181_ = lean_array_fget_borrowed(v_as_2174_, v_n_2180_);
lean_inc_ref(v_givenNameView_2173_);
lean_inc(v___x_2172_);
v___x_2182_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23(v_givenName_2170_, v_auxDeclToFullName_2171_, v___x_2172_, v_givenNameView_2173_, v___x_2181_);
if (lean_obj_tag(v___x_2182_) == 0)
{
v_i_2175_ = v_n_2180_;
goto _start;
}
else
{
lean_dec(v_n_2180_);
lean_dec_ref(v_givenNameView_2173_);
lean_dec(v___x_2172_);
return v___x_2182_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23(lean_object* v_givenName_2184_, lean_object* v_auxDeclToFullName_2185_, lean_object* v___x_2186_, lean_object* v_givenNameView_2187_, lean_object* v_x_2188_){
_start:
{
if (lean_obj_tag(v_x_2188_) == 0)
{
lean_object* v_cs_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; 
v_cs_2189_ = lean_ctor_get(v_x_2188_, 0);
v___x_2190_ = lean_array_get_size(v_cs_2189_);
v___x_2191_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg(v_givenName_2184_, v_auxDeclToFullName_2185_, v___x_2186_, v_givenNameView_2187_, v_cs_2189_, v___x_2190_);
return v___x_2191_;
}
else
{
lean_object* v_vs_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
v_vs_2192_ = lean_ctor_get(v_x_2188_, 0);
v___x_2193_ = lean_array_get_size(v_vs_2192_);
v___x_2194_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg(v_givenName_2184_, v_auxDeclToFullName_2185_, v___x_2186_, v_givenNameView_2187_, v_vs_2192_, v___x_2193_);
return v___x_2194_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23___boxed(lean_object* v_givenName_2195_, lean_object* v_auxDeclToFullName_2196_, lean_object* v___x_2197_, lean_object* v_givenNameView_2198_, lean_object* v_x_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23(v_givenName_2195_, v_auxDeclToFullName_2196_, v___x_2197_, v_givenNameView_2198_, v_x_2199_);
lean_dec_ref(v_x_2199_);
lean_dec(v_auxDeclToFullName_2196_);
lean_dec(v_givenName_2195_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg___boxed(lean_object* v_givenName_2201_, lean_object* v_auxDeclToFullName_2202_, lean_object* v___x_2203_, lean_object* v_givenNameView_2204_, lean_object* v_as_2205_, lean_object* v_i_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg(v_givenName_2201_, v_auxDeclToFullName_2202_, v___x_2203_, v_givenNameView_2204_, v_as_2205_, v_i_2206_);
lean_dec_ref(v_as_2205_);
lean_dec(v_auxDeclToFullName_2202_);
lean_dec(v_givenName_2201_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20(lean_object* v_givenName_2208_, lean_object* v_auxDeclToFullName_2209_, lean_object* v___x_2210_, lean_object* v_givenNameView_2211_, lean_object* v_t_2212_){
_start:
{
lean_object* v_root_2213_; lean_object* v_tail_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v_root_2213_ = lean_ctor_get(v_t_2212_, 0);
v_tail_2214_ = lean_ctor_get(v_t_2212_, 1);
v___x_2215_ = lean_array_get_size(v_tail_2214_);
lean_inc_ref(v_givenNameView_2211_);
lean_inc(v___x_2210_);
v___x_2216_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg(v_givenName_2208_, v_auxDeclToFullName_2209_, v___x_2210_, v_givenNameView_2211_, v_tail_2214_, v___x_2215_);
if (lean_obj_tag(v___x_2216_) == 0)
{
lean_object* v___x_2217_; 
v___x_2217_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23(v_givenName_2208_, v_auxDeclToFullName_2209_, v___x_2210_, v_givenNameView_2211_, v_root_2213_);
return v___x_2217_;
}
else
{
lean_dec_ref(v_givenNameView_2211_);
lean_dec(v___x_2210_);
return v___x_2216_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20___boxed(lean_object* v_givenName_2218_, lean_object* v_auxDeclToFullName_2219_, lean_object* v___x_2220_, lean_object* v_givenNameView_2221_, lean_object* v_t_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20(v_givenName_2218_, v_auxDeclToFullName_2219_, v___x_2220_, v_givenNameView_2221_, v_t_2222_);
lean_dec_ref(v_t_2222_);
lean_dec(v_auxDeclToFullName_2219_);
lean_dec(v_givenName_2218_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg(lean_object* v_localDecl_x3f_2224_, lean_object* v_givenName_2225_, lean_object* v_as_2226_, lean_object* v_i_2227_){
_start:
{
lean_object* v_zero_2228_; uint8_t v_isZero_2229_; 
v_zero_2228_ = lean_unsigned_to_nat(0u);
v_isZero_2229_ = lean_nat_dec_eq(v_i_2227_, v_zero_2228_);
if (v_isZero_2229_ == 1)
{
lean_object* v___x_2230_; 
lean_dec(v_i_2227_);
v___x_2230_ = lean_box(0);
return v___x_2230_;
}
else
{
lean_object* v_one_2231_; lean_object* v_n_2232_; lean_object* v___x_2233_; 
v_one_2231_ = lean_unsigned_to_nat(1u);
v_n_2232_ = lean_nat_sub(v_i_2227_, v_one_2231_);
lean_dec(v_i_2227_);
v___x_2233_ = lean_array_fget_borrowed(v_as_2226_, v_n_2232_);
if (lean_obj_tag(v___x_2233_) == 0)
{
v_i_2227_ = v_n_2232_;
goto _start;
}
else
{
lean_object* v_val_2235_; uint8_t v___x_2236_; 
v_val_2235_ = lean_ctor_get(v___x_2233_, 0);
v___x_2236_ = l_Lean_LocalDecl_isAuxDecl(v_val_2235_);
if (v___x_2236_ == 0)
{
if (lean_obj_tag(v_localDecl_x3f_2224_) == 0)
{
v_i_2227_ = v_n_2232_;
goto _start;
}
else
{
lean_dec(v_n_2232_);
lean_inc_ref(v_localDecl_x3f_2224_);
return v_localDecl_x3f_2224_;
}
}
else
{
lean_object* v___x_2238_; uint8_t v___x_2239_; 
v___x_2238_ = l_Lean_LocalDecl_userName(v_val_2235_);
v___x_2239_ = lean_name_eq(v___x_2238_, v_givenName_2225_);
lean_dec(v___x_2238_);
if (v___x_2239_ == 0)
{
v_i_2227_ = v_n_2232_;
goto _start;
}
else
{
lean_dec(v_n_2232_);
lean_inc_ref(v___x_2233_);
return v___x_2233_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg___boxed(lean_object* v_localDecl_x3f_2241_, lean_object* v_givenName_2242_, lean_object* v_as_2243_, lean_object* v_i_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg(v_localDecl_x3f_2241_, v_givenName_2242_, v_as_2243_, v_i_2244_);
lean_dec_ref(v_as_2243_);
lean_dec(v_givenName_2242_);
lean_dec(v_localDecl_x3f_2241_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg(lean_object* v_localDecl_x3f_2246_, lean_object* v_givenName_2247_, lean_object* v_as_2248_, lean_object* v_i_2249_){
_start:
{
lean_object* v_zero_2250_; uint8_t v_isZero_2251_; 
v_zero_2250_ = lean_unsigned_to_nat(0u);
v_isZero_2251_ = lean_nat_dec_eq(v_i_2249_, v_zero_2250_);
if (v_isZero_2251_ == 1)
{
lean_object* v___x_2252_; 
lean_dec(v_i_2249_);
v___x_2252_ = lean_box(0);
return v___x_2252_;
}
else
{
lean_object* v_one_2253_; lean_object* v_n_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v_one_2253_ = lean_unsigned_to_nat(1u);
v_n_2254_ = lean_nat_sub(v_i_2249_, v_one_2253_);
lean_dec(v_i_2249_);
v___x_2255_ = lean_array_fget_borrowed(v_as_2248_, v_n_2254_);
v___x_2256_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26(v_localDecl_x3f_2246_, v_givenName_2247_, v___x_2255_);
if (lean_obj_tag(v___x_2256_) == 0)
{
v_i_2249_ = v_n_2254_;
goto _start;
}
else
{
lean_dec(v_n_2254_);
return v___x_2256_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26(lean_object* v_localDecl_x3f_2258_, lean_object* v_givenName_2259_, lean_object* v_x_2260_){
_start:
{
if (lean_obj_tag(v_x_2260_) == 0)
{
lean_object* v_cs_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v_cs_2261_ = lean_ctor_get(v_x_2260_, 0);
v___x_2262_ = lean_array_get_size(v_cs_2261_);
v___x_2263_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg(v_localDecl_x3f_2258_, v_givenName_2259_, v_cs_2261_, v___x_2262_);
return v___x_2263_;
}
else
{
lean_object* v_vs_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; 
v_vs_2264_ = lean_ctor_get(v_x_2260_, 0);
v___x_2265_ = lean_array_get_size(v_vs_2264_);
v___x_2266_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg(v_localDecl_x3f_2258_, v_givenName_2259_, v_vs_2264_, v___x_2265_);
return v___x_2266_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26___boxed(lean_object* v_localDecl_x3f_2267_, lean_object* v_givenName_2268_, lean_object* v_x_2269_){
_start:
{
lean_object* v_res_2270_; 
v_res_2270_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26(v_localDecl_x3f_2267_, v_givenName_2268_, v_x_2269_);
lean_dec_ref(v_x_2269_);
lean_dec(v_givenName_2268_);
lean_dec(v_localDecl_x3f_2267_);
return v_res_2270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg___boxed(lean_object* v_localDecl_x3f_2271_, lean_object* v_givenName_2272_, lean_object* v_as_2273_, lean_object* v_i_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg(v_localDecl_x3f_2271_, v_givenName_2272_, v_as_2273_, v_i_2274_);
lean_dec_ref(v_as_2273_);
lean_dec(v_givenName_2272_);
lean_dec(v_localDecl_x3f_2271_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21(lean_object* v_localDecl_x3f_2276_, lean_object* v_givenName_2277_, lean_object* v_t_2278_){
_start:
{
lean_object* v_root_2279_; lean_object* v_tail_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v_root_2279_ = lean_ctor_get(v_t_2278_, 0);
v_tail_2280_ = lean_ctor_get(v_t_2278_, 1);
v___x_2281_ = lean_array_get_size(v_tail_2280_);
v___x_2282_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg(v_localDecl_x3f_2276_, v_givenName_2277_, v_tail_2280_, v___x_2281_);
if (lean_obj_tag(v___x_2282_) == 0)
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26(v_localDecl_x3f_2276_, v_givenName_2277_, v_root_2279_);
return v___x_2283_;
}
else
{
return v___x_2282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21___boxed(lean_object* v_localDecl_x3f_2284_, lean_object* v_givenName_2285_, lean_object* v_t_2286_){
_start:
{
lean_object* v_res_2287_; 
v_res_2287_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21(v_localDecl_x3f_2284_, v_givenName_2285_, v_t_2286_);
lean_dec_ref(v_t_2286_);
lean_dec(v_givenName_2285_);
lean_dec(v_localDecl_x3f_2284_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___lam__0(lean_object* v_auxDeclToFullName_2288_, lean_object* v_currNamespace_2289_, lean_object* v_decls_2290_, lean_object* v_givenNameView_2291_){
_start:
{
lean_object* v_givenName_2292_; lean_object* v_localDecl_x3f_2293_; 
lean_inc_ref(v_givenNameView_2291_);
v_givenName_2292_ = l_Lean_MacroScopesView_review(v_givenNameView_2291_);
v_localDecl_x3f_2293_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20(v_givenName_2292_, v_auxDeclToFullName_2288_, v_currNamespace_2289_, v_givenNameView_2291_, v_decls_2290_);
if (lean_obj_tag(v_localDecl_x3f_2293_) == 0)
{
lean_object* v___x_2294_; 
v___x_2294_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21(v_localDecl_x3f_2293_, v_givenName_2292_, v_decls_2290_);
lean_dec(v_givenName_2292_);
return v___x_2294_;
}
else
{
lean_dec(v_givenName_2292_);
return v_localDecl_x3f_2293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___lam__0___boxed(lean_object* v_auxDeclToFullName_2295_, lean_object* v_currNamespace_2296_, lean_object* v_decls_2297_, lean_object* v_givenNameView_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___lam__0(v_auxDeclToFullName_2295_, v_currNamespace_2296_, v_decls_2297_, v_givenNameView_2298_);
lean_dec_ref(v_decls_2297_);
lean_dec(v_auxDeclToFullName_2295_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13(lean_object* v_n_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
lean_object* v_lctx_2306_; lean_object* v_toCold_2307_; lean_object* v_decls_2308_; lean_object* v_auxDeclToFullName_2309_; lean_object* v_currNamespace_2310_; lean_object* v_view_2311_; lean_object* v_name_2312_; lean_object* v_findLocalDecl_x3f_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; 
v_lctx_2306_ = lean_ctor_get(v___y_2301_, 2);
v_toCold_2307_ = lean_ctor_get(v___y_2303_, 0);
v_decls_2308_ = lean_ctor_get(v_lctx_2306_, 1);
v_auxDeclToFullName_2309_ = lean_ctor_get(v_lctx_2306_, 2);
v_currNamespace_2310_ = lean_ctor_get(v_toCold_2307_, 4);
v_view_2311_ = l_Lean_extractMacroScopes(v_n_2300_);
v_name_2312_ = lean_ctor_get(v_view_2311_, 0);
lean_inc(v_name_2312_);
lean_inc_ref(v_decls_2308_);
lean_inc(v_currNamespace_2310_);
lean_inc(v_auxDeclToFullName_2309_);
v_findLocalDecl_x3f_2313_ = lean_alloc_closure((void*)(l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___lam__0___boxed), 4, 3);
lean_closure_set(v_findLocalDecl_x3f_2313_, 0, v_auxDeclToFullName_2309_);
lean_closure_set(v_findLocalDecl_x3f_2313_, 1, v_currNamespace_2310_);
lean_closure_set(v_findLocalDecl_x3f_2313_, 2, v_decls_2308_);
v___x_2314_ = lean_box(0);
v___x_2315_ = lean_box(0);
v___x_2316_ = l___private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22(v_view_2311_, v_findLocalDecl_x3f_2313_, v_name_2312_, v___x_2314_, v___x_2315_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
return v___x_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13___boxed(lean_object* v_n_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13(v_n_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
lean_dec(v___y_2319_);
lean_dec_ref(v___y_2318_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___lam__0(uint8_t v___x_2324_, lean_object* v_n_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v___x_2331_; 
v___x_2331_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13(v_n_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
if (lean_obj_tag(v___x_2331_) == 0)
{
lean_object* v_a_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2345_; 
v_a_2332_ = lean_ctor_get(v___x_2331_, 0);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2331_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2334_ = v___x_2331_;
v_isShared_2335_ = v_isSharedCheck_2345_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_a_2332_);
lean_dec(v___x_2331_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2345_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
if (lean_obj_tag(v_a_2332_) == 0)
{
uint8_t v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2339_; 
v___x_2336_ = 1;
v___x_2337_ = lean_box(v___x_2336_);
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 0, v___x_2337_);
v___x_2339_ = v___x_2334_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v___x_2337_);
v___x_2339_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
return v___x_2339_;
}
}
else
{
lean_object* v___x_2341_; lean_object* v___x_2343_; 
lean_dec_ref_known(v_a_2332_, 1);
v___x_2341_ = lean_box(v___x_2324_);
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 0, v___x_2341_);
v___x_2343_ = v___x_2334_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___x_2341_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
else
{
lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2353_; 
v_a_2346_ = lean_ctor_get(v___x_2331_, 0);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2331_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2348_ = v___x_2331_;
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_dec(v___x_2331_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2351_; 
if (v_isShared_2349_ == 0)
{
v___x_2351_ = v___x_2348_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_a_2346_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___lam__0___boxed(lean_object* v___x_2354_, lean_object* v_n_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
uint8_t v___x_47875__boxed_2361_; lean_object* v_res_2362_; 
v___x_47875__boxed_2361_ = lean_unbox(v___x_2354_);
v_res_2362_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___lam__0(v___x_47875__boxed_2361_, v_n_2355_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_);
lean_dec(v___y_2359_);
lean_dec_ref(v___y_2358_);
lean_dec(v___y_2357_);
lean_dec_ref(v___y_2356_);
return v_res_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(lean_object* v_n_u2080_2366_, uint8_t v_fullNames_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_){
_start:
{
uint8_t v___x_2373_; lean_object* v___f_2374_; lean_object* v___x_2375_; 
v___x_2373_ = 0;
v___f_2374_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___closed__0));
v___x_2375_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14(v_n_u2080_2366_, v_fullNames_2367_, v___x_2373_, v___f_2374_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___boxed(lean_object* v_n_u2080_2376_, lean_object* v_fullNames_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_){
_start:
{
uint8_t v_fullNames_boxed_2383_; lean_object* v_res_2384_; 
v_fullNames_boxed_2383_ = lean_unbox(v_fullNames_2377_);
v_res_2384_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v_n_u2080_2376_, v_fullNames_boxed_2383_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_);
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec(v___y_2379_);
lean_dec_ref(v___y_2378_);
return v_res_2384_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
lean_object* v_ref_2389_; lean_object* v___x_2390_; lean_object* v_a_2391_; lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2399_; 
v_ref_2389_ = lean_ctor_get(v___y_2386_, 2);
v___x_2390_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_2385_, v___y_2386_, v___y_2387_);
v_a_2391_ = lean_ctor_get(v___x_2390_, 0);
v_isSharedCheck_2399_ = !lean_is_exclusive(v___x_2390_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2393_ = v___x_2390_;
v_isShared_2394_ = v_isSharedCheck_2399_;
goto v_resetjp_2392_;
}
else
{
lean_inc(v_a_2391_);
lean_dec(v___x_2390_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2399_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
lean_object* v___x_2395_; lean_object* v___x_2397_; 
lean_inc(v_ref_2389_);
v___x_2395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2395_, 0, v_ref_2389_);
lean_ctor_set(v___x_2395_, 1, v_a_2391_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set_tag(v___x_2393_, 1);
lean_ctor_set(v___x_2393_, 0, v___x_2395_);
v___x_2397_ = v___x_2393_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___x_2395_);
v___x_2397_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
return v___x_2397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_2400_, v___y_2401_, v___y_2402_);
lean_dec(v___y_2402_);
lean_dec_ref(v___y_2401_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg(lean_object* v_o_2405_, lean_object* v___y_2406_){
_start:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v_env_2410_; lean_object* v___x_2411_; lean_object* v_toEnvExtension_2412_; lean_object* v_asyncMode_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; lean_object* v___x_2416_; lean_object* v_merged_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2425_; 
v___x_2408_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_2409_ = lean_st_ref_get(v___y_2406_);
v_env_2410_ = lean_ctor_get(v___x_2409_, 0);
lean_inc_ref(v_env_2410_);
lean_dec(v___x_2409_);
v___x_2411_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_2412_ = lean_ctor_get(v___x_2411_, 0);
v_asyncMode_2413_ = lean_ctor_get(v_toEnvExtension_2412_, 2);
v___x_2414_ = lean_box(0);
v___x_2415_ = 0;
v___x_2416_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_2408_, v___x_2411_, v_env_2410_, v_asyncMode_2413_, v___x_2414_, v___x_2415_);
v_merged_2417_ = lean_ctor_get(v___x_2416_, 0);
v_isSharedCheck_2425_ = !lean_is_exclusive(v___x_2416_);
if (v_isSharedCheck_2425_ == 0)
{
lean_object* v_unused_2426_; 
v_unused_2426_ = lean_ctor_get(v___x_2416_, 1);
lean_dec(v_unused_2426_);
v___x_2419_ = v___x_2416_;
v_isShared_2420_ = v_isSharedCheck_2425_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_merged_2417_);
lean_dec(v___x_2416_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2425_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v___x_2422_; 
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 1, v_merged_2417_);
lean_ctor_set(v___x_2419_, 0, v_o_2405_);
v___x_2422_ = v___x_2419_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v_o_2405_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v_merged_2417_);
v___x_2422_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2423_, 0, v___x_2422_);
return v___x_2423_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg___boxed(lean_object* v_o_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg(v_o_2427_, v___y_2428_);
lean_dec(v___y_2428_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2434_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2431_);
v___x_2435_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg(v___x_2434_, v___y_2432_);
return v___x_2435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___boxed(lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v_res_2439_; 
v_res_2439_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(v___y_2436_, v___y_2437_);
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
return v_res_2439_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; 
v___x_2441_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2442_ = l_Lean_stringToMessageData(v___x_2441_);
return v___x_2442_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2446_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2447_ = l_Lean_MessageData_ofFormat(v___x_2446_);
return v___x_2447_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2449_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2450_ = l_Lean_stringToMessageData(v___x_2449_);
return v___x_2450_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; 
v___x_2452_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2453_ = l_Lean_stringToMessageData(v___x_2452_);
return v___x_2453_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2455_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2456_ = l_Lean_stringToMessageData(v___x_2455_);
return v___x_2456_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2461_ = l_Lean_MessageData_ofFormat(v___x_2460_);
return v___x_2461_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2462_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2463_ = l_Lean_MessageData_hint_x27(v___x_2462_);
return v___x_2463_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2465_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2466_ = l_Lean_stringToMessageData(v___x_2465_);
return v___x_2466_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; 
v___x_2470_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2471_ = l_Lean_MessageData_ofFormat(v___x_2470_);
return v___x_2471_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2478_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2479_ = l_Lean_MessageData_ofFormat(v___x_2478_);
return v___x_2479_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2480_; lean_object* v___x_2481_; 
v___x_2480_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2481_, 0, v___x_2480_);
return v___x_2481_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_2483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2483_, 0, v___x_2482_);
return v___x_2483_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; 
v___x_2484_ = lean_box(1);
v___x_2485_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_2486_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2487_, 0, v___x_2486_);
lean_ctor_set(v___x_2487_, 1, v___x_2485_);
lean_ctor_set(v___x_2487_, 2, v___x_2484_);
return v___x_2487_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2490_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2491_ = lean_unsigned_to_nat(0u);
v___x_2492_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2492_, 0, v___x_2491_);
lean_ctor_set(v___x_2492_, 1, v___x_2491_);
lean_ctor_set(v___x_2492_, 2, v___x_2491_);
lean_ctor_set(v___x_2492_, 3, v___x_2491_);
lean_ctor_set(v___x_2492_, 4, v___x_2490_);
lean_ctor_set(v___x_2492_, 5, v___x_2490_);
lean_ctor_set(v___x_2492_, 6, v___x_2490_);
lean_ctor_set(v___x_2492_, 7, v___x_2490_);
lean_ctor_set(v___x_2492_, 8, v___x_2490_);
lean_ctor_set(v___x_2492_, 9, v___x_2490_);
lean_ctor_set(v___x_2492_, 10, v___x_2490_);
return v___x_2492_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2493_; 
v___x_2493_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v___x_2493_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2494_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2494_);
lean_ctor_set(v___x_2495_, 1, v___x_2494_);
return v___x_2495_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2496_ = lean_unsigned_to_nat(0u);
v___x_2497_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2498_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2497_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
lean_ctor_set(v___x_2498_, 2, v___x_2496_);
return v___x_2498_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2499_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2500_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2501_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2502_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2503_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
lean_ctor_set(v___x_2503_, 1, v___x_2501_);
lean_ctor_set(v___x_2503_, 2, v___x_2500_);
lean_ctor_set(v___x_2503_, 3, v___x_2501_);
lean_ctor_set(v___x_2503_, 4, v___x_2501_);
lean_ctor_set(v___x_2503_, 5, v___x_2501_);
lean_ctor_set(v___x_2503_, 6, v___x_2499_);
return v___x_2503_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___x_2504_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
lean_ctor_set(v___x_2505_, 2, v___x_2504_);
lean_ctor_set(v___x_2505_, 3, v___x_2504_);
lean_ctor_set(v___x_2505_, 4, v___x_2504_);
return v___x_2505_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2509_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2510_ = l_Lean_MessageData_ofFormat(v___x_2509_);
return v___x_2510_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2512_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2513_ = l_Lean_stringToMessageData(v___x_2512_);
return v___x_2513_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2515_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2516_ = l_Lean_stringToMessageData(v___x_2515_);
return v___x_2516_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2518_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2519_ = l_Lean_stringToMessageData(v___x_2518_);
return v___x_2519_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2522_ = l_Lean_stringToMessageData(v___x_2521_);
return v___x_2522_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2524_; lean_object* v___x_2525_; 
v___x_2524_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2525_ = l_Lean_stringToMessageData(v___x_2524_);
return v___x_2525_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2528_ = l_Lean_stringToMessageData(v___x_2527_);
return v___x_2528_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2530_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2531_ = l_Lean_stringToMessageData(v___x_2530_);
return v___x_2531_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2534_ = l_Lean_stringToMessageData(v___x_2533_);
return v___x_2534_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2536_; lean_object* v___x_2537_; 
v___x_2536_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2537_ = l_Lean_stringToMessageData(v___x_2536_);
return v___x_2537_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2539_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2540_ = l_Lean_stringToMessageData(v___x_2539_);
return v___x_2540_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; 
v___x_2542_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2543_ = l_Lean_stringToMessageData(v___x_2542_);
return v___x_2543_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; 
v___x_2545_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2546_ = l_Lean_stringToMessageData(v___x_2545_);
return v___x_2546_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2548_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2549_ = l_Lean_stringToMessageData(v___x_2548_);
return v___x_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v___x_2550_, lean_object* v___x_2551_, lean_object* v___f_2552_, uint8_t v___x_2553_, lean_object* v___x_2554_, lean_object* v___x_2555_, lean_object* v_a_2556_, lean_object* v_declName_2557_, lean_object* v_stx_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
lean_object* v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2569_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2630_; lean_object* v___y_2631_; lean_object* v___y_2632_; lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v_hint_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___x_2687_; uint8_t v___x_2688_; 
v___x_2687_ = l_Lean_Name_mkStr2(v___x_2550_, v___x_2551_);
lean_inc(v_stx_2558_);
v___x_2688_ = l_Lean_Syntax_isOfKind(v_stx_2558_, v___x_2687_);
lean_dec(v___x_2687_);
if (v___x_2688_ == 0)
{
lean_object* v___x_2689_; lean_object* v___x_2690_; 
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___x_2689_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2690_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2689_, v___y_2559_, v___y_2560_);
return v___x_2690_;
}
else
{
lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___y_2696_; lean_object* v___y_2697_; lean_object* v___y_2698_; lean_object* v___y_2699_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v_val_2702_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2731_; lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v___y_2734_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v_msg_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v___y_2818_; lean_object* v___y_2819_; lean_object* v___y_2820_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v_a_2962_; lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v_since_x3f_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v_typeChanged_x3f_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3018_; lean_object* v_text_x3f_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v_id_x3f_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___x_3044_; uint8_t v___x_3045_; 
v___x_2691_ = lean_unsigned_to_nat(0u);
v___x_2692_ = lean_unsigned_to_nat(1u);
v___x_3044_ = l_Lean_Syntax_getArg(v_stx_2558_, v___x_2692_);
v___x_3045_ = l_Lean_Syntax_isNone(v___x_3044_);
if (v___x_3045_ == 0)
{
uint8_t v___x_3046_; 
lean_inc(v___x_3044_);
v___x_3046_ = l_Lean_Syntax_matchesNull(v___x_3044_, v___x_2692_);
if (v___x_3046_ == 0)
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
lean_dec(v___x_3044_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___x_3047_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3048_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3047_, v___y_2559_, v___y_2560_);
return v___x_3048_;
}
else
{
lean_object* v___x_3049_; lean_object* v___x_3050_; 
v___x_3049_ = l_Lean_Syntax_getArg(v___x_3044_, v___x_2691_);
lean_dec(v___x_3044_);
v___x_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3050_, 0, v___x_3049_);
v_id_x3f_3032_ = v___x_3050_;
v___y_3033_ = v___y_2559_;
v___y_3034_ = v___y_2560_;
goto v___jp_3031_;
}
}
else
{
lean_object* v___x_3051_; 
lean_dec(v___x_3044_);
v___x_3051_ = lean_box(0);
v_id_x3f_3032_ = v___x_3051_;
v___y_3033_ = v___y_2559_;
v___y_3034_ = v___y_2560_;
goto v___jp_3031_;
}
v___jp_2693_:
{
lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2703_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2704_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2705_ = lean_box(0);
v___x_2706_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2707_, 0, v___f_2552_);
v___x_2708_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2708_, 0, v___x_2704_);
lean_ctor_set(v___x_2708_, 1, v___x_2705_);
lean_ctor_set(v___x_2708_, 2, v___x_2705_);
lean_ctor_set(v___x_2708_, 3, v___x_2705_);
lean_ctor_set(v___x_2708_, 4, v___x_2706_);
lean_ctor_set(v___x_2708_, 5, v___x_2707_);
lean_inc(v_val_2702_);
v___x_2709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2709_, 0, v_val_2702_);
lean_ctor_set(v___x_2709_, 1, v_val_2702_);
v___x_2710_ = l_Lean_Syntax_ofRange(v___x_2709_, v___x_2688_);
v___x_2711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2710_);
v___x_2712_ = 4;
v___x_2713_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2713_, 0, v___x_2708_);
lean_ctor_set(v___x_2713_, 1, v___x_2711_);
lean_ctor_set(v___x_2713_, 2, v___x_2705_);
lean_ctor_set_uint8(v___x_2713_, sizeof(void*)*3, v___x_2712_);
v___x_2714_ = lean_mk_empty_array_with_capacity(v___x_2692_);
v___x_2715_ = lean_array_push(v___x_2714_, v___x_2713_);
v___x_2716_ = l_Lean_MessageData_hint(v___x_2703_, v___x_2715_, v___x_2705_, v___x_2705_, v___x_2553_, v___y_2697_, v___y_2700_);
lean_dec_ref(v___x_2715_);
if (lean_obj_tag(v___x_2716_) == 0)
{
lean_object* v_a_2717_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2717_);
lean_dec_ref_known(v___x_2716_, 1);
v___y_2647_ = v___y_2694_;
v___y_2648_ = v___y_2695_;
v___y_2649_ = v___y_2696_;
v___y_2650_ = v___y_2698_;
v___y_2651_ = v___y_2699_;
v___y_2652_ = v___y_2701_;
v_hint_2653_ = v_a_2717_;
v___y_2654_ = v___y_2697_;
v___y_2655_ = v___y_2700_;
goto v___jp_2646_;
}
else
{
lean_object* v_a_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2725_; 
lean_dec(v___y_2701_);
lean_dec(v___y_2699_);
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2696_);
lean_dec(v___y_2695_);
lean_dec_ref(v___y_2694_);
lean_dec(v_stx_2558_);
v_a_2718_ = lean_ctor_get(v___x_2716_, 0);
v_isSharedCheck_2725_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2725_ == 0)
{
v___x_2720_ = v___x_2716_;
v_isShared_2721_ = v_isSharedCheck_2725_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_a_2718_);
lean_dec(v___x_2716_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2725_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v___x_2723_; 
if (v_isShared_2721_ == 0)
{
v___x_2723_ = v___x_2720_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v_a_2718_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
return v___x_2723_;
}
}
}
}
v___jp_2726_:
{
if (lean_obj_tag(v___y_2734_) == 0)
{
lean_dec_ref(v___f_2552_);
v___y_2678_ = v___y_2727_;
v___y_2679_ = v___y_2728_;
v___y_2680_ = v___y_2730_;
v___y_2681_ = v___y_2729_;
v___y_2682_ = v___y_2731_;
v___y_2683_ = v___y_2732_;
v___y_2684_ = v___y_2733_;
v___y_2685_ = v___y_2734_;
goto v___jp_2677_;
}
else
{
lean_object* v_val_2735_; lean_object* v___x_2736_; 
v_val_2735_ = lean_ctor_get(v___y_2734_, 0);
v___x_2736_ = l_Lean_Syntax_getTailPos_x3f(v_val_2735_, v___x_2688_);
if (lean_obj_tag(v___x_2736_) == 1)
{
lean_object* v_val_2737_; 
v_val_2737_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_val_2737_);
lean_dec_ref_known(v___x_2736_, 1);
v___y_2694_ = v___y_2727_;
v___y_2695_ = v___y_2728_;
v___y_2696_ = v___y_2730_;
v___y_2697_ = v___y_2729_;
v___y_2698_ = v___y_2731_;
v___y_2699_ = v___y_2732_;
v___y_2700_ = v___y_2733_;
v___y_2701_ = v___y_2734_;
v_val_2702_ = v_val_2737_;
goto v___jp_2693_;
}
else
{
lean_dec(v___x_2736_);
lean_dec_ref(v___f_2552_);
v___y_2678_ = v___y_2727_;
v___y_2679_ = v___y_2728_;
v___y_2680_ = v___y_2730_;
v___y_2681_ = v___y_2729_;
v___y_2682_ = v___y_2731_;
v___y_2683_ = v___y_2732_;
v___y_2684_ = v___y_2733_;
v___y_2685_ = v___y_2734_;
goto v___jp_2677_;
}
}
}
v___jp_2738_:
{
lean_object* v___x_2748_; 
lean_inc_ref(v___y_2743_);
v___x_2748_ = l_Lean_Environment_findConstVal_x3f(v___y_2743_, v_declName_2557_, v___x_2553_);
if (lean_obj_tag(v___x_2748_) == 1)
{
lean_object* v_val_2749_; lean_object* v___x_2750_; 
v_val_2749_ = lean_ctor_get(v___x_2748_, 0);
lean_inc(v_val_2749_);
lean_dec_ref_known(v___x_2748_, 1);
v___x_2750_ = l_Lean_Environment_findConstVal_x3f(v___y_2743_, v___y_2739_, v___x_2553_);
if (lean_obj_tag(v___x_2750_) == 1)
{
lean_object* v_val_2751_; uint8_t v___x_2752_; uint8_t v___x_2753_; uint8_t v___x_2754_; lean_object* v___x_2755_; uint64_t v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; 
v_val_2751_ = lean_ctor_get(v___x_2750_, 0);
lean_inc(v_val_2751_);
lean_dec_ref_known(v___x_2750_, 1);
v___x_2752_ = 1;
v___x_2753_ = 0;
v___x_2754_ = 2;
v___x_2755_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2755_, 0, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 1, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 2, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 3, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 4, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 5, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 6, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 7, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 8, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 9, v___x_2752_);
lean_ctor_set_uint8(v___x_2755_, 10, v___x_2753_);
lean_ctor_set_uint8(v___x_2755_, 11, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 12, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 13, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 14, v___x_2754_);
lean_ctor_set_uint8(v___x_2755_, 15, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 16, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 17, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 18, v___x_2688_);
lean_ctor_set_uint8(v___x_2755_, 19, v___x_2553_);
lean_ctor_set_uint8(v___x_2755_, 20, v___x_2688_);
v___x_2756_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2755_);
v___x_2757_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2757_, 0, v___x_2755_);
lean_ctor_set_uint64(v___x_2757_, sizeof(void*)*1, v___x_2756_);
v___x_2758_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_2759_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2760_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2761_ = lean_box(0);
lean_inc(v___x_2554_);
v___x_2762_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2762_, 0, v___x_2757_);
lean_ctor_set(v___x_2762_, 1, v___x_2554_);
lean_ctor_set(v___x_2762_, 2, v___x_2759_);
lean_ctor_set(v___x_2762_, 3, v___x_2760_);
lean_ctor_set(v___x_2762_, 4, v___x_2761_);
lean_ctor_set(v___x_2762_, 5, v___x_2691_);
lean_ctor_set(v___x_2762_, 6, v___x_2761_);
lean_ctor_set_uint8(v___x_2762_, sizeof(void*)*7, v___x_2553_);
lean_ctor_set_uint8(v___x_2762_, sizeof(void*)*7 + 1, v___x_2553_);
lean_ctor_set_uint8(v___x_2762_, sizeof(void*)*7 + 2, v___x_2553_);
lean_ctor_set_uint8(v___x_2762_, sizeof(void*)*7 + 3, v___x_2688_);
v___x_2763_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2764_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2765_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2763_);
lean_ctor_set(v___x_2766_, 1, v___x_2764_);
lean_ctor_set(v___x_2766_, 2, v___x_2554_);
lean_ctor_set(v___x_2766_, 3, v___x_2758_);
lean_ctor_set(v___x_2766_, 4, v___x_2765_);
v___x_2767_ = lean_st_mk_ref(v___x_2766_);
v___x_2768_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_2749_, v_val_2751_, v___x_2762_, v___x_2767_, v___y_2746_, v___y_2747_);
lean_dec_ref_known(v___x_2762_, 7);
if (lean_obj_tag(v___x_2768_) == 0)
{
lean_object* v_a_2769_; lean_object* v___x_2770_; uint8_t v___x_2771_; 
v_a_2769_ = lean_ctor_get(v___x_2768_, 0);
lean_inc(v_a_2769_);
lean_dec_ref_known(v___x_2768_, 1);
v___x_2770_ = lean_st_ref_get(v___x_2767_);
lean_dec(v___x_2767_);
lean_dec(v___x_2770_);
v___x_2771_ = lean_unbox(v_a_2769_);
lean_dec(v_a_2769_);
if (v___x_2771_ == 0)
{
if (lean_obj_tag(v___y_2745_) == 0)
{
if (lean_obj_tag(v___y_2741_) == 0)
{
v___y_2727_ = v_val_2751_;
v___y_2728_ = v___y_2740_;
v___y_2729_ = v___y_2746_;
v___y_2730_ = v_val_2749_;
v___y_2731_ = v___y_2741_;
v___y_2732_ = v___y_2742_;
v___y_2733_ = v___y_2747_;
v___y_2734_ = v___y_2744_;
goto v___jp_2726_;
}
else
{
lean_object* v_val_2772_; lean_object* v___x_2773_; 
v_val_2772_ = lean_ctor_get(v___y_2741_, 0);
v___x_2773_ = l_Lean_Syntax_getTailPos_x3f(v_val_2772_, v___x_2688_);
if (lean_obj_tag(v___x_2773_) == 0)
{
v___y_2727_ = v_val_2751_;
v___y_2728_ = v___y_2740_;
v___y_2729_ = v___y_2746_;
v___y_2730_ = v_val_2749_;
v___y_2731_ = v___y_2741_;
v___y_2732_ = v___y_2742_;
v___y_2733_ = v___y_2747_;
v___y_2734_ = v___y_2744_;
goto v___jp_2726_;
}
else
{
lean_object* v_val_2774_; 
v_val_2774_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_val_2774_);
lean_dec_ref_known(v___x_2773_, 1);
v___y_2694_ = v_val_2751_;
v___y_2695_ = v___y_2740_;
v___y_2696_ = v_val_2749_;
v___y_2697_ = v___y_2746_;
v___y_2698_ = v___y_2741_;
v___y_2699_ = v___y_2742_;
v___y_2700_ = v___y_2747_;
v___y_2701_ = v___y_2744_;
v_val_2702_ = v_val_2774_;
goto v___jp_2693_;
}
}
}
else
{
lean_dec_ref_known(v___y_2745_, 1);
lean_dec(v_val_2751_);
lean_dec(v_val_2749_);
lean_dec_ref(v___f_2552_);
v___y_2630_ = v___y_2740_;
v___y_2631_ = v___y_2741_;
v___y_2632_ = v___y_2742_;
v___y_2633_ = v___y_2744_;
v___y_2634_ = v___y_2746_;
v___y_2635_ = v___y_2747_;
goto v___jp_2629_;
}
}
else
{
lean_dec(v_val_2751_);
lean_dec(v_val_2749_);
lean_dec_ref(v___f_2552_);
if (lean_obj_tag(v___y_2745_) == 0)
{
v___y_2630_ = v___y_2740_;
v___y_2631_ = v___y_2741_;
v___y_2632_ = v___y_2742_;
v___y_2633_ = v___y_2744_;
v___y_2634_ = v___y_2746_;
v___y_2635_ = v___y_2747_;
goto v___jp_2629_;
}
else
{
lean_object* v___x_2775_; lean_object* v___x_2776_; 
lean_dec_ref_known(v___y_2745_, 1);
v___x_2775_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2776_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2775_, v___y_2746_, v___y_2747_);
if (lean_obj_tag(v___x_2776_) == 0)
{
lean_dec_ref_known(v___x_2776_, 1);
v___y_2630_ = v___y_2740_;
v___y_2631_ = v___y_2741_;
v___y_2632_ = v___y_2742_;
v___y_2633_ = v___y_2744_;
v___y_2634_ = v___y_2746_;
v___y_2635_ = v___y_2747_;
goto v___jp_2629_;
}
else
{
lean_object* v_a_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2784_; 
lean_dec(v___y_2744_);
lean_dec(v___y_2742_);
lean_dec(v___y_2741_);
lean_dec(v___y_2740_);
lean_dec(v_stx_2558_);
v_a_2777_ = lean_ctor_get(v___x_2776_, 0);
v_isSharedCheck_2784_ = !lean_is_exclusive(v___x_2776_);
if (v_isSharedCheck_2784_ == 0)
{
v___x_2779_ = v___x_2776_;
v_isShared_2780_ = v_isSharedCheck_2784_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_a_2777_);
lean_dec(v___x_2776_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2784_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
lean_object* v___x_2782_; 
if (v_isShared_2780_ == 0)
{
v___x_2782_ = v___x_2779_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v_a_2777_);
v___x_2782_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
return v___x_2782_;
}
}
}
}
}
}
else
{
lean_object* v_a_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2792_; 
lean_dec(v___x_2767_);
lean_dec(v_val_2751_);
lean_dec(v_val_2749_);
lean_dec(v___y_2745_);
lean_dec(v___y_2744_);
lean_dec(v___y_2742_);
lean_dec(v___y_2741_);
lean_dec(v___y_2740_);
lean_dec(v_stx_2558_);
lean_dec_ref(v___f_2552_);
v_a_2785_ = lean_ctor_get(v___x_2768_, 0);
v_isSharedCheck_2792_ = !lean_is_exclusive(v___x_2768_);
if (v_isSharedCheck_2792_ == 0)
{
v___x_2787_ = v___x_2768_;
v_isShared_2788_ = v_isSharedCheck_2792_;
goto v_resetjp_2786_;
}
else
{
lean_inc(v_a_2785_);
lean_dec(v___x_2768_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2792_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v___x_2790_; 
if (v_isShared_2788_ == 0)
{
v___x_2790_ = v___x_2787_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v_a_2785_);
v___x_2790_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
return v___x_2790_;
}
}
}
}
else
{
lean_dec(v___x_2750_);
lean_dec(v_val_2749_);
lean_dec(v___y_2745_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___y_2630_ = v___y_2740_;
v___y_2631_ = v___y_2741_;
v___y_2632_ = v___y_2742_;
v___y_2633_ = v___y_2744_;
v___y_2634_ = v___y_2746_;
v___y_2635_ = v___y_2747_;
goto v___jp_2629_;
}
}
else
{
lean_dec(v___x_2748_);
lean_dec(v___y_2745_);
lean_dec_ref(v___y_2743_);
lean_dec(v___y_2739_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___y_2630_ = v___y_2740_;
v___y_2631_ = v___y_2741_;
v___y_2632_ = v___y_2742_;
v___y_2633_ = v___y_2744_;
v___y_2634_ = v___y_2746_;
v___y_2635_ = v___y_2747_;
goto v___jp_2629_;
}
}
v___jp_2793_:
{
lean_object* v___x_2804_; 
v___x_2804_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msg_2801_, v___y_2802_, v___y_2803_);
if (lean_obj_tag(v___x_2804_) == 0)
{
lean_dec_ref_known(v___x_2804_, 1);
v___y_2739_ = v___y_2794_;
v___y_2740_ = v___y_2795_;
v___y_2741_ = v___y_2796_;
v___y_2742_ = v___y_2797_;
v___y_2743_ = v___y_2798_;
v___y_2744_ = v___y_2799_;
v___y_2745_ = v___y_2800_;
v___y_2746_ = v___y_2802_;
v___y_2747_ = v___y_2803_;
goto v___jp_2738_;
}
else
{
lean_object* v_a_2805_; lean_object* v___x_2807_; uint8_t v_isShared_2808_; uint8_t v_isSharedCheck_2812_; 
lean_dec(v___y_2800_);
lean_dec(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec(v___y_2797_);
lean_dec(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec(v___y_2794_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v_a_2805_ = lean_ctor_get(v___x_2804_, 0);
v_isSharedCheck_2812_ = !lean_is_exclusive(v___x_2804_);
if (v_isSharedCheck_2812_ == 0)
{
v___x_2807_ = v___x_2804_;
v_isShared_2808_ = v_isSharedCheck_2812_;
goto v_resetjp_2806_;
}
else
{
lean_inc(v_a_2805_);
lean_dec(v___x_2804_);
v___x_2807_ = lean_box(0);
v_isShared_2808_ = v_isSharedCheck_2812_;
goto v_resetjp_2806_;
}
v_resetjp_2806_:
{
lean_object* v___x_2810_; 
if (v_isShared_2808_ == 0)
{
v___x_2810_ = v___x_2807_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2811_; 
v_reuseFailAlloc_2811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2811_, 0, v_a_2805_);
v___x_2810_ = v_reuseFailAlloc_2811_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
return v___x_2810_;
}
}
}
}
v___jp_2813_:
{
if (lean_obj_tag(v___y_2816_) == 1)
{
lean_object* v_val_2821_; lean_object* v___x_2822_; 
v_val_2821_ = lean_ctor_get(v___y_2816_, 0);
lean_inc_n(v_val_2821_, 2);
v___x_2822_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_val_2821_, v___x_2553_, v___y_2819_, v___y_2820_);
if (lean_obj_tag(v___x_2822_) == 0)
{
lean_object* v___x_2823_; lean_object* v_env_2824_; lean_object* v___x_2825_; lean_object* v_a_2826_; lean_object* v___x_2827_; uint8_t v___x_2828_; 
lean_dec_ref_known(v___x_2822_, 1);
v___x_2823_ = lean_st_ref_get(v___y_2820_);
v_env_2824_ = lean_ctor_get(v___x_2823_, 0);
lean_inc_ref(v_env_2824_);
lean_dec(v___x_2823_);
v___x_2825_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(v___y_2819_, v___y_2820_);
v_a_2826_ = lean_ctor_get(v___x_2825_, 0);
lean_inc(v_a_2826_);
lean_dec_ref(v___x_2825_);
v___x_2827_ = l_Lean_Linter_linter_deprecated;
v___x_2828_ = l_Lean_Linter_getLinterValue(v___x_2827_, v_a_2826_);
lean_dec(v_a_2826_);
if (v___x_2828_ == 0)
{
lean_dec_ref(v___x_2555_);
v___y_2739_ = v_val_2821_;
v___y_2740_ = v___y_2814_;
v___y_2741_ = v___y_2815_;
v___y_2742_ = v___y_2816_;
v___y_2743_ = v_env_2824_;
v___y_2744_ = v___y_2817_;
v___y_2745_ = v___y_2818_;
v___y_2746_ = v___y_2819_;
v___y_2747_ = v___y_2820_;
goto v___jp_2738_;
}
else
{
lean_object* v___x_2829_; lean_object* v___x_2830_; uint8_t v___x_2831_; 
v___x_2829_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2819_);
v___x_2830_ = l_Lean_Linter_linter_deprecated_deprecatedTarget;
v___x_2831_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_2829_, v___x_2830_);
lean_dec_ref(v___x_2829_);
if (v___x_2831_ == 0)
{
lean_dec_ref(v___x_2555_);
v___y_2739_ = v_val_2821_;
v___y_2740_ = v___y_2814_;
v___y_2741_ = v___y_2815_;
v___y_2742_ = v___y_2816_;
v___y_2743_ = v_env_2824_;
v___y_2744_ = v___y_2817_;
v___y_2745_ = v___y_2818_;
v___y_2746_ = v___y_2819_;
v___y_2747_ = v___y_2820_;
goto v___jp_2738_;
}
else
{
lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2832_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2824_, v_val_2821_);
lean_inc(v_val_2821_);
lean_inc_ref(v_env_2824_);
v___x_2833_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v___x_2555_, v_a_2556_, v___x_2553_, v_env_2824_, v_val_2821_, v___x_2832_);
lean_dec(v___x_2832_);
if (lean_obj_tag(v___x_2833_) == 1)
{
lean_object* v_val_2834_; lean_object* v_name_2835_; lean_object* v_newName_x3f_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; 
v_val_2834_ = lean_ctor_get(v___x_2833_, 0);
lean_inc(v_val_2834_);
lean_dec_ref_known(v___x_2833_, 1);
v_name_2835_ = lean_ctor_get(v___x_2830_, 0);
v_newName_x3f_2836_ = lean_ctor_get(v_val_2834_, 0);
lean_inc(v_newName_x3f_2836_);
lean_dec(v_val_2834_);
v___x_2837_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_name_2835_);
v___x_2838_ = l_Lean_MessageData_ofName(v_name_2835_);
v___x_2839_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2837_);
lean_ctor_set(v___x_2839_, 1, v___x_2838_);
v___x_2840_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2841_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2839_);
lean_ctor_set(v___x_2841_, 1, v___x_2840_);
v___x_2842_ = l_Lean_MessageData_note(v___x_2841_);
if (lean_obj_tag(v_newName_x3f_2836_) == 0)
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
v___x_2843_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2821_);
v___x_2844_ = l_Lean_MessageData_ofConstName(v_val_2821_, v___x_2688_);
v___x_2845_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2843_);
lean_ctor_set(v___x_2845_, 1, v___x_2844_);
v___x_2846_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2847_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2847_, 0, v___x_2845_);
lean_ctor_set(v___x_2847_, 1, v___x_2846_);
lean_inc(v_declName_2557_);
v___x_2848_ = l_Lean_MessageData_ofConstName(v_declName_2557_, v___x_2688_);
v___x_2849_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2849_, 0, v___x_2847_);
lean_ctor_set(v___x_2849_, 1, v___x_2848_);
v___x_2850_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2851_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2849_);
lean_ctor_set(v___x_2851_, 1, v___x_2850_);
v___x_2852_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2851_);
lean_ctor_set(v___x_2852_, 1, v___x_2842_);
v___x_2853_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2852_, v___y_2819_, v___y_2820_);
if (lean_obj_tag(v___x_2853_) == 0)
{
lean_dec_ref_known(v___x_2853_, 1);
v___y_2739_ = v_val_2821_;
v___y_2740_ = v___y_2814_;
v___y_2741_ = v___y_2815_;
v___y_2742_ = v___y_2816_;
v___y_2743_ = v_env_2824_;
v___y_2744_ = v___y_2817_;
v___y_2745_ = v___y_2818_;
v___y_2746_ = v___y_2819_;
v___y_2747_ = v___y_2820_;
goto v___jp_2738_;
}
else
{
lean_object* v_a_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2861_; 
lean_dec_ref(v_env_2824_);
lean_dec_ref_known(v___y_2816_, 1);
lean_dec(v_val_2821_);
lean_dec(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v_a_2854_ = lean_ctor_get(v___x_2853_, 0);
v_isSharedCheck_2861_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_2861_ == 0)
{
v___x_2856_ = v___x_2853_;
v_isShared_2857_ = v_isSharedCheck_2861_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_a_2854_);
lean_dec(v___x_2853_);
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
lean_object* v_val_2862_; uint8_t v___x_2863_; 
v_val_2862_ = lean_ctor_get(v_newName_x3f_2836_, 0);
lean_inc(v_val_2862_);
lean_dec_ref_known(v_newName_x3f_2836_, 1);
v___x_2863_ = lean_name_eq(v_val_2862_, v_val_2821_);
if (v___x_2863_ == 0)
{
lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2864_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2821_);
v___x_2865_ = l_Lean_MessageData_ofConstName(v_val_2821_, v___x_2688_);
v___x_2866_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2864_);
lean_ctor_set(v___x_2866_, 1, v___x_2865_);
v___x_2867_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2868_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2868_, 0, v___x_2866_);
lean_ctor_set(v___x_2868_, 1, v___x_2867_);
lean_inc(v_val_2862_);
v___x_2869_ = l_Lean_MessageData_ofConstName(v_val_2862_, v___x_2688_);
lean_inc_ref_n(v___x_2869_, 2);
v___x_2870_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2868_);
lean_ctor_set(v___x_2870_, 1, v___x_2869_);
v___x_2871_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2872_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2872_, 0, v___x_2870_);
lean_ctor_set(v___x_2872_, 1, v___x_2871_);
lean_inc(v_declName_2557_);
v___x_2873_ = l_Lean_MessageData_ofConstName(v_declName_2557_, v___x_2688_);
v___x_2874_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2874_, 0, v___x_2872_);
lean_ctor_set(v___x_2874_, 1, v___x_2873_);
v___x_2875_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2876_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2876_, 0, v___x_2874_);
lean_ctor_set(v___x_2876_, 1, v___x_2875_);
v___x_2877_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2876_);
lean_ctor_set(v___x_2877_, 1, v___x_2869_);
v___x_2878_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2879_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2877_);
lean_ctor_set(v___x_2879_, 1, v___x_2878_);
v___x_2880_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2880_, 0, v___x_2879_);
lean_ctor_set(v___x_2880_, 1, v___x_2842_);
if (lean_obj_tag(v___y_2817_) == 1)
{
lean_object* v_val_2881_; lean_object* v___x_2882_; 
v_val_2881_ = lean_ctor_get(v___y_2817_, 0);
v___x_2882_ = l_Lean_Syntax_getRange_x3f(v_val_2881_, v___x_2688_);
if (lean_obj_tag(v___x_2882_) == 0)
{
lean_dec_ref(v___x_2869_);
lean_dec(v_val_2862_);
v___y_2794_ = v_val_2821_;
v___y_2795_ = v___y_2814_;
v___y_2796_ = v___y_2815_;
v___y_2797_ = v___y_2816_;
v___y_2798_ = v_env_2824_;
v___y_2799_ = v___y_2817_;
v___y_2800_ = v___y_2818_;
v_msg_2801_ = v___x_2880_;
v___y_2802_ = v___y_2819_;
v___y_2803_ = v___y_2820_;
goto v___jp_2793_;
}
else
{
lean_object* v___x_2884_; uint8_t v_isShared_2885_; uint8_t v_isSharedCheck_2945_; 
v_isSharedCheck_2945_ = !lean_is_exclusive(v___x_2882_);
if (v_isSharedCheck_2945_ == 0)
{
lean_object* v_unused_2946_; 
v_unused_2946_ = lean_ctor_get(v___x_2882_, 0);
lean_dec(v_unused_2946_);
v___x_2884_ = v___x_2882_;
v_isShared_2885_ = v_isSharedCheck_2945_;
goto v_resetjp_2883_;
}
else
{
lean_dec(v___x_2882_);
v___x_2884_ = lean_box(0);
v_isShared_2885_ = v_isSharedCheck_2945_;
goto v_resetjp_2883_;
}
v_resetjp_2883_:
{
uint8_t v___x_2886_; uint8_t v___x_2887_; uint8_t v___x_2888_; lean_object* v___x_2889_; uint64_t v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2886_ = 1;
v___x_2887_ = 0;
v___x_2888_ = 2;
v___x_2889_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2889_, 0, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 1, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 2, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 3, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 4, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 5, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 6, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 7, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 8, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 9, v___x_2886_);
lean_ctor_set_uint8(v___x_2889_, 10, v___x_2887_);
lean_ctor_set_uint8(v___x_2889_, 11, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 12, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 13, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 14, v___x_2888_);
lean_ctor_set_uint8(v___x_2889_, 15, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 16, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 17, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 18, v___x_2831_);
lean_ctor_set_uint8(v___x_2889_, 19, v___x_2863_);
lean_ctor_set_uint8(v___x_2889_, 20, v___x_2831_);
v___x_2890_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2889_);
v___x_2891_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2891_, 0, v___x_2889_);
lean_ctor_set_uint64(v___x_2891_, sizeof(void*)*1, v___x_2890_);
v___x_2892_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_2893_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2894_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2895_ = lean_box(0);
lean_inc_n(v___x_2554_, 2);
v___x_2896_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2896_, 0, v___x_2891_);
lean_ctor_set(v___x_2896_, 1, v___x_2554_);
lean_ctor_set(v___x_2896_, 2, v___x_2893_);
lean_ctor_set(v___x_2896_, 3, v___x_2894_);
lean_ctor_set(v___x_2896_, 4, v___x_2895_);
lean_ctor_set(v___x_2896_, 5, v___x_2691_);
lean_ctor_set(v___x_2896_, 6, v___x_2895_);
lean_ctor_set_uint8(v___x_2896_, sizeof(void*)*7, v___x_2553_);
lean_ctor_set_uint8(v___x_2896_, sizeof(void*)*7 + 1, v___x_2553_);
lean_ctor_set_uint8(v___x_2896_, sizeof(void*)*7 + 2, v___x_2553_);
lean_ctor_set_uint8(v___x_2896_, sizeof(void*)*7 + 3, v___x_2688_);
v___x_2897_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2898_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2899_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2900_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2897_);
lean_ctor_set(v___x_2900_, 1, v___x_2898_);
lean_ctor_set(v___x_2900_, 2, v___x_2554_);
lean_ctor_set(v___x_2900_, 3, v___x_2892_);
lean_ctor_set(v___x_2900_, 4, v___x_2899_);
v___x_2901_ = lean_st_mk_ref(v___x_2900_);
v___x_2902_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v_val_2862_, v___x_2553_, v___x_2896_, v___x_2901_, v___y_2819_, v___y_2820_);
lean_dec_ref_known(v___x_2896_, 7);
if (lean_obj_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; lean_object* v___x_2904_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_a_2903_);
lean_dec_ref_known(v___x_2902_, 1);
v___x_2904_ = lean_st_ref_get(v___x_2901_);
lean_dec(v___x_2901_);
lean_dec(v___x_2904_);
if (lean_obj_tag(v_a_2903_) == 1)
{
lean_object* v_val_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2936_; 
v_val_2905_ = lean_ctor_get(v_a_2903_, 0);
v_isSharedCheck_2936_ = !lean_is_exclusive(v_a_2903_);
if (v_isSharedCheck_2936_ == 0)
{
v___x_2907_ = v_a_2903_;
v_isShared_2908_ = v_isSharedCheck_2936_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_val_2905_);
lean_dec(v_a_2903_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2936_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2915_; 
v___x_2909_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2910_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
lean_ctor_set(v___x_2910_, 1, v___x_2869_);
v___x_2911_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2912_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2910_);
lean_ctor_set(v___x_2912_, 1, v___x_2911_);
v___x_2913_ = l_Lean_Name_toString(v_val_2905_, v___x_2688_);
if (v_isShared_2885_ == 0)
{
lean_ctor_set(v___x_2884_, 0, v___x_2913_);
v___x_2915_ = v___x_2884_;
goto v_reusejp_2914_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v___x_2913_);
v___x_2915_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2914_;
}
v_reusejp_2914_:
{
lean_object* v___x_2916_; uint8_t v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2922_; 
v___x_2916_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2915_);
lean_ctor_set(v___x_2916_, 1, v___x_2895_);
lean_ctor_set(v___x_2916_, 2, v___x_2895_);
lean_ctor_set(v___x_2916_, 3, v___x_2895_);
lean_ctor_set(v___x_2916_, 4, v___x_2895_);
lean_ctor_set(v___x_2916_, 5, v___x_2895_);
v___x_2917_ = 0;
v___x_2918_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2918_, 0, v___x_2916_);
lean_ctor_set(v___x_2918_, 1, v___x_2895_);
lean_ctor_set(v___x_2918_, 2, v___x_2895_);
lean_ctor_set_uint8(v___x_2918_, sizeof(void*)*3, v___x_2917_);
v___x_2919_ = lean_mk_empty_array_with_capacity(v___x_2692_);
v___x_2920_ = lean_array_push(v___x_2919_, v___x_2918_);
lean_inc(v_val_2881_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 0, v_val_2881_);
v___x_2922_ = v___x_2907_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v_val_2881_);
v___x_2922_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
lean_object* v___x_2923_; 
v___x_2923_ = l_Lean_MessageData_hint(v___x_2912_, v___x_2920_, v___x_2922_, v___x_2895_, v___x_2553_, v___y_2819_, v___y_2820_);
lean_dec_ref(v___x_2920_);
if (lean_obj_tag(v___x_2923_) == 0)
{
lean_object* v_a_2924_; lean_object* v___x_2925_; 
v_a_2924_ = lean_ctor_get(v___x_2923_, 0);
lean_inc(v_a_2924_);
lean_dec_ref_known(v___x_2923_, 1);
v___x_2925_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2880_);
lean_ctor_set(v___x_2925_, 1, v_a_2924_);
v___y_2794_ = v_val_2821_;
v___y_2795_ = v___y_2814_;
v___y_2796_ = v___y_2815_;
v___y_2797_ = v___y_2816_;
v___y_2798_ = v_env_2824_;
v___y_2799_ = v___y_2817_;
v___y_2800_ = v___y_2818_;
v_msg_2801_ = v___x_2925_;
v___y_2802_ = v___y_2819_;
v___y_2803_ = v___y_2820_;
goto v___jp_2793_;
}
else
{
lean_object* v_a_2926_; lean_object* v___x_2928_; uint8_t v_isShared_2929_; uint8_t v_isSharedCheck_2933_; 
lean_dec_ref_known(v___y_2817_, 1);
lean_dec_ref_known(v___x_2880_, 2);
lean_dec_ref(v_env_2824_);
lean_dec_ref_known(v___y_2816_, 1);
lean_dec(v_val_2821_);
lean_dec(v___y_2818_);
lean_dec(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v_a_2926_ = lean_ctor_get(v___x_2923_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v___x_2923_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2928_ = v___x_2923_;
v_isShared_2929_ = v_isSharedCheck_2933_;
goto v_resetjp_2927_;
}
else
{
lean_inc(v_a_2926_);
lean_dec(v___x_2923_);
v___x_2928_ = lean_box(0);
v_isShared_2929_ = v_isSharedCheck_2933_;
goto v_resetjp_2927_;
}
v_resetjp_2927_:
{
lean_object* v___x_2931_; 
if (v_isShared_2929_ == 0)
{
v___x_2931_ = v___x_2928_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_a_2926_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_2903_);
lean_del_object(v___x_2884_);
lean_dec_ref(v___x_2869_);
v___y_2794_ = v_val_2821_;
v___y_2795_ = v___y_2814_;
v___y_2796_ = v___y_2815_;
v___y_2797_ = v___y_2816_;
v___y_2798_ = v_env_2824_;
v___y_2799_ = v___y_2817_;
v___y_2800_ = v___y_2818_;
v_msg_2801_ = v___x_2880_;
v___y_2802_ = v___y_2819_;
v___y_2803_ = v___y_2820_;
goto v___jp_2793_;
}
}
else
{
lean_object* v_a_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_2944_; 
lean_dec(v___x_2901_);
lean_del_object(v___x_2884_);
lean_dec_ref_known(v___y_2817_, 1);
lean_dec_ref_known(v___x_2880_, 2);
lean_dec_ref(v___x_2869_);
lean_dec_ref(v_env_2824_);
lean_dec_ref_known(v___y_2816_, 1);
lean_dec(v_val_2821_);
lean_dec(v___y_2818_);
lean_dec(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v_a_2937_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2944_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2944_ == 0)
{
v___x_2939_ = v___x_2902_;
v_isShared_2940_ = v_isSharedCheck_2944_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_a_2937_);
lean_dec(v___x_2902_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_2944_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v___x_2942_; 
if (v_isShared_2940_ == 0)
{
v___x_2942_ = v___x_2939_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v_a_2937_);
v___x_2942_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
return v___x_2942_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_2869_);
lean_dec(v_val_2862_);
v___y_2794_ = v_val_2821_;
v___y_2795_ = v___y_2814_;
v___y_2796_ = v___y_2815_;
v___y_2797_ = v___y_2816_;
v___y_2798_ = v_env_2824_;
v___y_2799_ = v___y_2817_;
v___y_2800_ = v___y_2818_;
v_msg_2801_ = v___x_2880_;
v___y_2802_ = v___y_2819_;
v___y_2803_ = v___y_2820_;
goto v___jp_2793_;
}
}
else
{
lean_dec(v_val_2862_);
lean_dec_ref(v___x_2842_);
v___y_2739_ = v_val_2821_;
v___y_2740_ = v___y_2814_;
v___y_2741_ = v___y_2815_;
v___y_2742_ = v___y_2816_;
v___y_2743_ = v_env_2824_;
v___y_2744_ = v___y_2817_;
v___y_2745_ = v___y_2818_;
v___y_2746_ = v___y_2819_;
v___y_2747_ = v___y_2820_;
goto v___jp_2738_;
}
}
}
else
{
lean_dec(v___x_2833_);
v___y_2739_ = v_val_2821_;
v___y_2740_ = v___y_2814_;
v___y_2741_ = v___y_2815_;
v___y_2742_ = v___y_2816_;
v___y_2743_ = v_env_2824_;
v___y_2744_ = v___y_2817_;
v___y_2745_ = v___y_2818_;
v___y_2746_ = v___y_2819_;
v___y_2747_ = v___y_2820_;
goto v___jp_2738_;
}
}
}
}
else
{
lean_object* v_a_2947_; lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2954_; 
lean_dec_ref_known(v___y_2816_, 1);
lean_dec(v_val_2821_);
lean_dec(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v_a_2947_ = lean_ctor_get(v___x_2822_, 0);
v_isSharedCheck_2954_ = !lean_is_exclusive(v___x_2822_);
if (v_isSharedCheck_2954_ == 0)
{
v___x_2949_ = v___x_2822_;
v_isShared_2950_ = v_isSharedCheck_2954_;
goto v_resetjp_2948_;
}
else
{
lean_inc(v_a_2947_);
lean_dec(v___x_2822_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2954_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v___x_2952_; 
if (v_isShared_2950_ == 0)
{
v___x_2952_ = v___x_2949_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v_a_2947_);
v___x_2952_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
return v___x_2952_;
}
}
}
}
else
{
lean_dec(v___y_2818_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___y_2630_ = v___y_2814_;
v___y_2631_ = v___y_2815_;
v___y_2632_ = v___y_2816_;
v___y_2633_ = v___y_2817_;
v___y_2634_ = v___y_2819_;
v___y_2635_ = v___y_2820_;
goto v___jp_2629_;
}
}
v___jp_2955_:
{
lean_object* v___x_2963_; uint8_t v___x_2964_; 
lean_inc(v_declName_2557_);
v___x_2963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2963_, 0, v_declName_2557_);
v___x_2964_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_a_2962_, v___x_2963_);
lean_dec_ref_known(v___x_2963_, 1);
if (v___x_2964_ == 0)
{
v___y_2814_ = v___y_2957_;
v___y_2815_ = v___y_2958_;
v___y_2816_ = v_a_2962_;
v___y_2817_ = v___y_2959_;
v___y_2818_ = v___y_2961_;
v___y_2819_ = v___y_2956_;
v___y_2820_ = v___y_2960_;
goto v___jp_2813_;
}
else
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v_a_2971_; lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2978_; 
lean_dec(v_a_2962_);
lean_dec(v___y_2961_);
lean_dec(v___y_2959_);
lean_dec(v___y_2958_);
lean_dec(v___y_2957_);
lean_dec(v_stx_2558_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___x_2965_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2966_ = l_Lean_MessageData_ofConstName(v_declName_2557_, v___x_2688_);
v___x_2967_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2965_);
lean_ctor_set(v___x_2967_, 1, v___x_2966_);
v___x_2968_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2969_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2967_);
lean_ctor_set(v___x_2969_, 1, v___x_2968_);
v___x_2970_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2969_, v___y_2956_, v___y_2960_);
v_a_2971_ = lean_ctor_get(v___x_2970_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2970_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2973_ = v___x_2970_;
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
else
{
lean_inc(v_a_2971_);
lean_dec(v___x_2970_);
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
v___jp_2979_:
{
if (lean_obj_tag(v___y_2981_) == 0)
{
lean_object* v___x_2986_; 
v___x_2986_ = lean_box(0);
v___y_2956_ = v___y_2984_;
v___y_2957_ = v_since_x3f_2983_;
v___y_2958_ = v___y_2980_;
v___y_2959_ = v___y_2981_;
v___y_2960_ = v___y_2985_;
v___y_2961_ = v___y_2982_;
v_a_2962_ = v___x_2986_;
goto v___jp_2955_;
}
else
{
lean_object* v_val_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
v_val_2987_ = lean_ctor_get(v___y_2981_, 0);
v___x_2988_ = lean_box(0);
lean_inc(v_val_2987_);
v___x_2989_ = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_val_2987_, v___x_2988_, v___y_2984_, v___y_2985_);
if (lean_obj_tag(v___x_2989_) == 0)
{
lean_object* v_a_2990_; lean_object* v___x_2991_; 
v_a_2990_ = lean_ctor_get(v___x_2989_, 0);
lean_inc(v_a_2990_);
lean_dec_ref_known(v___x_2989_, 1);
v___x_2991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2991_, 0, v_a_2990_);
v___y_2956_ = v___y_2984_;
v___y_2957_ = v_since_x3f_2983_;
v___y_2958_ = v___y_2980_;
v___y_2959_ = v___y_2981_;
v___y_2960_ = v___y_2985_;
v___y_2961_ = v___y_2982_;
v_a_2962_ = v___x_2991_;
goto v___jp_2955_;
}
else
{
lean_object* v_a_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_2999_; 
lean_dec_ref_known(v___y_2981_, 1);
lean_dec(v_since_x3f_2983_);
lean_dec(v___y_2982_);
lean_dec(v___y_2980_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v_a_2992_ = lean_ctor_get(v___x_2989_, 0);
v_isSharedCheck_2999_ = !lean_is_exclusive(v___x_2989_);
if (v_isSharedCheck_2999_ == 0)
{
v___x_2994_ = v___x_2989_;
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_a_2992_);
lean_dec(v___x_2989_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2997_; 
if (v_isShared_2995_ == 0)
{
v___x_2997_ = v___x_2994_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_a_2992_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
}
}
}
v___jp_3000_:
{
lean_object* v___x_3007_; lean_object* v___x_3008_; uint8_t v___x_3009_; 
v___x_3007_ = lean_unsigned_to_nat(4u);
v___x_3008_ = l_Lean_Syntax_getArg(v_stx_2558_, v___x_3007_);
v___x_3009_ = l_Lean_Syntax_isNone(v___x_3008_);
if (v___x_3009_ == 0)
{
lean_object* v___x_3010_; uint8_t v___x_3011_; 
v___x_3010_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3008_);
v___x_3011_ = l_Lean_Syntax_matchesNull(v___x_3008_, v___x_3010_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3012_; lean_object* v___x_3013_; 
lean_dec(v___x_3008_);
lean_dec(v_typeChanged_x3f_3004_);
lean_dec(v___y_3003_);
lean_dec(v___y_3002_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___x_3012_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3013_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3012_, v___y_3005_, v___y_3006_);
return v___x_3013_;
}
else
{
lean_object* v___x_3014_; lean_object* v___x_3015_; 
v___x_3014_ = l_Lean_Syntax_getArg(v___x_3008_, v___y_3001_);
lean_dec(v___x_3008_);
v___x_3015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3015_, 0, v___x_3014_);
v___y_2980_ = v___y_3002_;
v___y_2981_ = v___y_3003_;
v___y_2982_ = v_typeChanged_x3f_3004_;
v_since_x3f_2983_ = v___x_3015_;
v___y_2984_ = v___y_3005_;
v___y_2985_ = v___y_3006_;
goto v___jp_2979_;
}
}
else
{
lean_object* v___x_3016_; 
lean_dec(v___x_3008_);
v___x_3016_ = lean_box(0);
v___y_2980_ = v___y_3002_;
v___y_2981_ = v___y_3003_;
v___y_2982_ = v_typeChanged_x3f_3004_;
v_since_x3f_2983_ = v___x_3016_;
v___y_2984_ = v___y_3005_;
v___y_2985_ = v___y_3006_;
goto v___jp_2979_;
}
}
v___jp_3017_:
{
lean_object* v___x_3022_; lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3022_ = lean_unsigned_to_nat(3u);
v___x_3023_ = l_Lean_Syntax_getArg(v_stx_2558_, v___x_3022_);
v___x_3024_ = l_Lean_Syntax_isNone(v___x_3023_);
if (v___x_3024_ == 0)
{
uint8_t v___x_3025_; 
lean_inc(v___x_3023_);
v___x_3025_ = l_Lean_Syntax_matchesNull(v___x_3023_, v___x_2692_);
if (v___x_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
lean_dec(v___x_3023_);
lean_dec(v_text_x3f_3019_);
lean_dec(v___y_3018_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___x_3026_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3027_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3026_, v___y_3020_, v___y_3021_);
return v___x_3027_;
}
else
{
lean_object* v___x_3028_; lean_object* v___x_3029_; 
v___x_3028_ = l_Lean_Syntax_getArg(v___x_3023_, v___x_2691_);
lean_dec(v___x_3023_);
v___x_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3029_, 0, v___x_3028_);
v___y_3001_ = v___x_3022_;
v___y_3002_ = v_text_x3f_3019_;
v___y_3003_ = v___y_3018_;
v_typeChanged_x3f_3004_ = v___x_3029_;
v___y_3005_ = v___y_3020_;
v___y_3006_ = v___y_3021_;
goto v___jp_3000_;
}
}
else
{
lean_object* v___x_3030_; 
lean_dec(v___x_3023_);
v___x_3030_ = lean_box(0);
v___y_3001_ = v___x_3022_;
v___y_3002_ = v_text_x3f_3019_;
v___y_3003_ = v___y_3018_;
v_typeChanged_x3f_3004_ = v___x_3030_;
v___y_3005_ = v___y_3020_;
v___y_3006_ = v___y_3021_;
goto v___jp_3000_;
}
}
v___jp_3031_:
{
lean_object* v___x_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; 
v___x_3035_ = lean_unsigned_to_nat(2u);
v___x_3036_ = l_Lean_Syntax_getArg(v_stx_2558_, v___x_3035_);
v___x_3037_ = l_Lean_Syntax_isNone(v___x_3036_);
if (v___x_3037_ == 0)
{
uint8_t v___x_3038_; 
lean_inc(v___x_3036_);
v___x_3038_ = l_Lean_Syntax_matchesNull(v___x_3036_, v___x_2692_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
lean_dec(v___x_3036_);
lean_dec(v_id_x3f_3032_);
lean_dec(v_stx_2558_);
lean_dec(v_declName_2557_);
lean_dec_ref(v___x_2555_);
lean_dec(v___x_2554_);
lean_dec_ref(v___f_2552_);
v___x_3039_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3040_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3039_, v___y_3033_, v___y_3034_);
return v___x_3040_;
}
else
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3041_ = l_Lean_Syntax_getArg(v___x_3036_, v___x_2691_);
lean_dec(v___x_3036_);
v___x_3042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3041_);
v___y_3018_ = v_id_x3f_3032_;
v_text_x3f_3019_ = v___x_3042_;
v___y_3020_ = v___y_3033_;
v___y_3021_ = v___y_3034_;
goto v___jp_3017_;
}
}
else
{
lean_object* v___x_3043_; 
lean_dec(v___x_3036_);
v___x_3043_ = lean_box(0);
v___y_3018_ = v_id_x3f_3032_;
v_text_x3f_3019_ = v___x_3043_;
v___y_3020_ = v___y_3033_;
v___y_3021_ = v___y_3034_;
goto v___jp_3017_;
}
}
}
v___jp_2562_:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2566_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2566_, 0, v___y_2565_);
lean_ctor_set(v___x_2566_, 1, v___y_2564_);
lean_ctor_set(v___x_2566_, 2, v___y_2563_);
v___x_2567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2566_);
return v___x_2567_;
}
v___jp_2568_:
{
if (lean_obj_tag(v___y_2569_) == 0)
{
lean_object* v___x_2574_; 
v___x_2574_ = l_Lean_Linter_mkSinceHint(v_stx_2558_, v___y_2572_, v___y_2573_);
if (lean_obj_tag(v___x_2574_) == 0)
{
lean_object* v_a_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; 
v_a_2575_ = lean_ctor_get(v___x_2574_, 0);
lean_inc(v_a_2575_);
lean_dec_ref_known(v___x_2574_, 1);
v___x_2576_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2577_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2576_);
lean_ctor_set(v___x_2577_, 1, v_a_2575_);
v___x_2578_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2577_, v___y_2572_, v___y_2573_);
if (lean_obj_tag(v___x_2578_) == 0)
{
lean_dec_ref_known(v___x_2578_, 1);
v___y_2563_ = v___y_2569_;
v___y_2564_ = v___y_2570_;
v___y_2565_ = v___y_2571_;
goto v___jp_2562_;
}
else
{
lean_object* v_a_2579_; lean_object* v___x_2581_; uint8_t v_isShared_2582_; uint8_t v_isSharedCheck_2586_; 
lean_dec(v___y_2571_);
lean_dec(v___y_2570_);
v_a_2579_ = lean_ctor_get(v___x_2578_, 0);
v_isSharedCheck_2586_ = !lean_is_exclusive(v___x_2578_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2581_ = v___x_2578_;
v_isShared_2582_ = v_isSharedCheck_2586_;
goto v_resetjp_2580_;
}
else
{
lean_inc(v_a_2579_);
lean_dec(v___x_2578_);
v___x_2581_ = lean_box(0);
v_isShared_2582_ = v_isSharedCheck_2586_;
goto v_resetjp_2580_;
}
v_resetjp_2580_:
{
lean_object* v___x_2584_; 
if (v_isShared_2582_ == 0)
{
v___x_2584_ = v___x_2581_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_a_2579_);
v___x_2584_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
return v___x_2584_;
}
}
}
}
else
{
lean_object* v_a_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
lean_dec(v___y_2571_);
lean_dec(v___y_2570_);
v_a_2587_ = lean_ctor_get(v___x_2574_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2574_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2589_ = v___x_2574_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_a_2587_);
lean_dec(v___x_2574_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2587_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
else
{
lean_dec(v_stx_2558_);
v___y_2563_ = v___y_2569_;
v___y_2564_ = v___y_2570_;
v___y_2565_ = v___y_2571_;
goto v___jp_2562_;
}
}
v___jp_2595_:
{
if (lean_obj_tag(v___y_2600_) == 0)
{
if (lean_obj_tag(v___y_2598_) == 0)
{
lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2602_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2603_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2602_, v___y_2596_, v___y_2597_);
if (lean_obj_tag(v___x_2603_) == 0)
{
lean_dec_ref_known(v___x_2603_, 1);
v___y_2569_ = v___y_2601_;
v___y_2570_ = v___y_2598_;
v___y_2571_ = v___y_2599_;
v___y_2572_ = v___y_2596_;
v___y_2573_ = v___y_2597_;
goto v___jp_2568_;
}
else
{
lean_object* v_a_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2611_; 
lean_dec(v___y_2601_);
lean_dec(v___y_2599_);
lean_dec(v_stx_2558_);
v_a_2604_ = lean_ctor_get(v___x_2603_, 0);
v_isSharedCheck_2611_ = !lean_is_exclusive(v___x_2603_);
if (v_isSharedCheck_2611_ == 0)
{
v___x_2606_ = v___x_2603_;
v_isShared_2607_ = v_isSharedCheck_2611_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_a_2604_);
lean_dec(v___x_2603_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2611_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2609_; 
if (v_isShared_2607_ == 0)
{
v___x_2609_ = v___x_2606_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2610_; 
v_reuseFailAlloc_2610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2610_, 0, v_a_2604_);
v___x_2609_ = v_reuseFailAlloc_2610_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
return v___x_2609_;
}
}
}
}
else
{
v___y_2569_ = v___y_2601_;
v___y_2570_ = v___y_2598_;
v___y_2571_ = v___y_2599_;
v___y_2572_ = v___y_2596_;
v___y_2573_ = v___y_2597_;
goto v___jp_2568_;
}
}
else
{
lean_dec_ref_known(v___y_2600_, 1);
v___y_2569_ = v___y_2601_;
v___y_2570_ = v___y_2598_;
v___y_2571_ = v___y_2599_;
v___y_2572_ = v___y_2596_;
v___y_2573_ = v___y_2597_;
goto v___jp_2568_;
}
}
v___jp_2612_:
{
if (lean_obj_tag(v___y_2614_) == 0)
{
lean_object* v___x_2619_; 
v___x_2619_ = lean_box(0);
v___y_2596_ = v___y_2613_;
v___y_2597_ = v___y_2615_;
v___y_2598_ = v___y_2618_;
v___y_2599_ = v___y_2616_;
v___y_2600_ = v___y_2617_;
v___y_2601_ = v___x_2619_;
goto v___jp_2595_;
}
else
{
lean_object* v_val_2620_; lean_object* v___x_2622_; uint8_t v_isShared_2623_; uint8_t v_isSharedCheck_2628_; 
v_val_2620_ = lean_ctor_get(v___y_2614_, 0);
v_isSharedCheck_2628_ = !lean_is_exclusive(v___y_2614_);
if (v_isSharedCheck_2628_ == 0)
{
v___x_2622_ = v___y_2614_;
v_isShared_2623_ = v_isSharedCheck_2628_;
goto v_resetjp_2621_;
}
else
{
lean_inc(v_val_2620_);
lean_dec(v___y_2614_);
v___x_2622_ = lean_box(0);
v_isShared_2623_ = v_isSharedCheck_2628_;
goto v_resetjp_2621_;
}
v_resetjp_2621_:
{
lean_object* v___x_2624_; lean_object* v___x_2626_; 
v___x_2624_ = l_Lean_TSyntax_getString(v_val_2620_);
lean_dec(v_val_2620_);
if (v_isShared_2623_ == 0)
{
lean_ctor_set(v___x_2622_, 0, v___x_2624_);
v___x_2626_ = v___x_2622_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2627_; 
v_reuseFailAlloc_2627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2627_, 0, v___x_2624_);
v___x_2626_ = v_reuseFailAlloc_2627_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
v___y_2596_ = v___y_2613_;
v___y_2597_ = v___y_2615_;
v___y_2598_ = v___y_2618_;
v___y_2599_ = v___y_2616_;
v___y_2600_ = v___y_2617_;
v___y_2601_ = v___x_2626_;
goto v___jp_2595_;
}
}
}
}
v___jp_2629_:
{
if (lean_obj_tag(v___y_2631_) == 0)
{
lean_object* v___x_2636_; 
v___x_2636_ = lean_box(0);
v___y_2613_ = v___y_2634_;
v___y_2614_ = v___y_2630_;
v___y_2615_ = v___y_2635_;
v___y_2616_ = v___y_2632_;
v___y_2617_ = v___y_2633_;
v___y_2618_ = v___x_2636_;
goto v___jp_2612_;
}
else
{
lean_object* v_val_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2645_; 
v_val_2637_ = lean_ctor_get(v___y_2631_, 0);
v_isSharedCheck_2645_ = !lean_is_exclusive(v___y_2631_);
if (v_isSharedCheck_2645_ == 0)
{
v___x_2639_ = v___y_2631_;
v_isShared_2640_ = v_isSharedCheck_2645_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_val_2637_);
lean_dec(v___y_2631_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2645_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2641_; lean_object* v___x_2643_; 
v___x_2641_ = l_Lean_TSyntax_getString(v_val_2637_);
lean_dec(v_val_2637_);
if (v_isShared_2640_ == 0)
{
lean_ctor_set(v___x_2639_, 0, v___x_2641_);
v___x_2643_ = v___x_2639_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2644_; 
v_reuseFailAlloc_2644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2644_, 0, v___x_2641_);
v___x_2643_ = v_reuseFailAlloc_2644_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
v___y_2613_ = v___y_2634_;
v___y_2614_ = v___y_2630_;
v___y_2615_ = v___y_2635_;
v___y_2616_ = v___y_2632_;
v___y_2617_ = v___y_2633_;
v___y_2618_ = v___x_2643_;
goto v___jp_2612_;
}
}
}
}
v___jp_2646_:
{
lean_object* v_type_2656_; lean_object* v_type_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
v_type_2656_ = lean_ctor_get(v___y_2647_, 2);
lean_inc_ref(v_type_2656_);
lean_dec_ref(v___y_2647_);
v_type_2657_ = lean_ctor_get(v___y_2649_, 2);
lean_inc_ref(v_type_2657_);
lean_dec_ref(v___y_2649_);
v___x_2658_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2659_ = l_Lean_indentExpr(v_type_2656_);
v___x_2660_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2660_, 0, v___x_2658_);
lean_ctor_set(v___x_2660_, 1, v___x_2659_);
v___x_2661_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2662_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2660_);
lean_ctor_set(v___x_2662_, 1, v___x_2661_);
v___x_2663_ = l_Lean_indentExpr(v_type_2657_);
v___x_2664_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2662_);
lean_ctor_set(v___x_2664_, 1, v___x_2663_);
v___x_2665_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2666_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2666_, 0, v___x_2664_);
lean_ctor_set(v___x_2666_, 1, v___x_2665_);
v___x_2667_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2666_);
lean_ctor_set(v___x_2667_, 1, v_hint_2653_);
v___x_2668_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2667_, v___y_2654_, v___y_2655_);
if (lean_obj_tag(v___x_2668_) == 0)
{
lean_dec_ref_known(v___x_2668_, 1);
v___y_2630_ = v___y_2648_;
v___y_2631_ = v___y_2650_;
v___y_2632_ = v___y_2651_;
v___y_2633_ = v___y_2652_;
v___y_2634_ = v___y_2654_;
v___y_2635_ = v___y_2655_;
goto v___jp_2629_;
}
else
{
lean_object* v_a_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2676_; 
lean_dec(v___y_2652_);
lean_dec(v___y_2651_);
lean_dec(v___y_2650_);
lean_dec(v___y_2648_);
lean_dec(v_stx_2558_);
v_a_2669_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2676_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2676_ == 0)
{
v___x_2671_ = v___x_2668_;
v_isShared_2672_ = v_isSharedCheck_2676_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_a_2669_);
lean_dec(v___x_2668_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2676_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2674_; 
if (v_isShared_2672_ == 0)
{
v___x_2674_ = v___x_2671_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v_a_2669_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
return v___x_2674_;
}
}
}
}
v___jp_2677_:
{
lean_object* v___x_2686_; 
v___x_2686_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___y_2647_ = v___y_2678_;
v___y_2648_ = v___y_2679_;
v___y_2649_ = v___y_2680_;
v___y_2650_ = v___y_2682_;
v___y_2651_ = v___y_2683_;
v___y_2652_ = v___y_2685_;
v_hint_2653_ = v___x_2686_;
v___y_2654_ = v___y_2681_;
v___y_2655_ = v___y_2684_;
goto v___jp_2646_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v___x_3052_, lean_object* v___x_3053_, lean_object* v___f_3054_, lean_object* v___x_3055_, lean_object* v___x_3056_, lean_object* v___x_3057_, lean_object* v_a_3058_, lean_object* v_declName_3059_, lean_object* v_stx_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_){
_start:
{
uint8_t v___x_48386__boxed_3064_; lean_object* v_res_3065_; 
v___x_48386__boxed_3064_ = lean_unbox(v___x_3055_);
v_res_3065_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v___x_3052_, v___x_3053_, v___f_3054_, v___x_48386__boxed_3064_, v___x_3056_, v___x_3057_, v_a_3058_, v_declName_3059_, v_stx_3060_, v___y_3061_, v___y_3062_);
lean_dec(v___y_3062_);
lean_dec_ref(v___y_3061_);
lean_dec_ref(v_a_3058_);
return v_res_3065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_3083_; lean_object* v___f_3084_; lean_object* v___f_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; uint8_t v___x_3090_; lean_object* v___x_3091_; 
v___f_3083_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3084_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3085_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3086_ = lean_box(1);
v___x_3087_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3088_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3089_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3090_ = 0;
v___x_3091_ = l_Lean_registerParametricAttributeExt___redArg(v___x_3089_, v___x_3090_, v___f_3083_, v___x_3090_);
if (lean_obj_tag(v___x_3091_) == 0)
{
lean_object* v_a_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___f_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
v_a_3092_ = lean_ctor_get(v___x_3091_, 0);
lean_inc_n(v_a_3092_, 2);
lean_dec_ref_known(v___x_3091_, 1);
v___x_3093_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3094_ = lean_box(v___x_3090_);
v___f_3095_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed), 12, 7);
lean_closure_set(v___f_3095_, 0, v___x_3088_);
lean_closure_set(v___f_3095_, 1, v___x_3093_);
lean_closure_set(v___f_3095_, 2, v___f_3084_);
lean_closure_set(v___f_3095_, 3, v___x_3094_);
lean_closure_set(v___f_3095_, 4, v___x_3086_);
lean_closure_set(v___f_3095_, 5, v___x_3087_);
lean_closure_set(v___f_3095_, 6, v_a_3092_);
v___x_3096_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3097_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v___f_3095_);
lean_ctor_set(v___x_3097_, 2, v___f_3085_);
lean_ctor_set(v___x_3097_, 3, v___f_3083_);
lean_ctor_set_uint8(v___x_3097_, sizeof(void*)*4, v___x_3090_);
v___x_3098_ = l_Lean_registerParametricAttributeForExt___redArg(v___x_3097_, v_a_3092_);
return v___x_3098_;
}
else
{
lean_object* v_a_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3106_; 
v_a_3099_ = lean_ctor_get(v___x_3091_, 0);
v_isSharedCheck_3106_ = !lean_is_exclusive(v___x_3091_);
if (v_isSharedCheck_3106_ == 0)
{
v___x_3101_ = v___x_3091_;
v_isShared_3102_ = v_isSharedCheck_3106_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_a_3099_);
lean_dec(v___x_3091_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3106_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v___x_3104_; 
if (v_isShared_3102_ == 0)
{
v___x_3104_ = v___x_3101_;
goto v_reusejp_3103_;
}
else
{
lean_object* v_reuseFailAlloc_3105_; 
v_reuseFailAlloc_3105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3105_, 0, v_a_3099_);
v___x_3104_ = v_reuseFailAlloc_3105_;
goto v_reusejp_3103_;
}
v_reusejp_3103_:
{
return v___x_3104_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_a_3107_){
_start:
{
lean_object* v_res_3108_; 
v_res_3108_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_3109_, lean_object* v_msg_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_){
_start:
{
lean_object* v___x_3114_; 
v___x_3114_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_3110_, v___y_3111_, v___y_3112_);
return v___x_3114_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_3115_, lean_object* v_msg_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v_res_3120_; 
v_res_3120_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(v_00_u03b1_3115_, v_msg_3116_, v___y_3117_, v___y_3118_);
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object* v_00_u03b2_3121_){
_start:
{
lean_object* v___x_3122_; 
v___x_3122_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3122_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg(){
_start:
{
lean_object* v___x_3124_; 
v___x_3124_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3124_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v___dummy_3125_){
_start:
{
lean_object* v_res_3126_; 
v_res_3126_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
return v_res_3126_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_3127_){
_start:
{
lean_object* v___x_3128_; 
v___x_3128_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10(lean_object* v_o_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_){
_start:
{
lean_object* v___x_3133_; 
v___x_3133_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___redArg(v_o_3129_, v___y_3131_);
return v___x_3133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10___boxed(lean_object* v_o_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_){
_start:
{
lean_object* v_res_3138_; 
v_res_3138_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4_spec__10(v_o_3134_, v___y_3135_, v___y_3136_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
return v_res_3138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object* v_00_u03b2_3139_, lean_object* v_m_3140_, lean_object* v_a_3141_){
_start:
{
lean_object* v___x_3142_; 
v___x_3142_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_3140_, v_a_3141_);
return v___x_3142_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object* v_00_u03b2_3143_, lean_object* v_m_3144_, lean_object* v_a_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(v_00_u03b2_3143_, v_m_3144_, v_a_3145_);
lean_dec(v_a_3145_);
lean_dec_ref(v_m_3144_);
return v_res_3146_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8(lean_object* v_00_u03b2_3147_, lean_object* v_x_3148_, lean_object* v_x_3149_){
_start:
{
uint8_t v___x_3150_; 
v___x_3150_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___redArg(v_x_3148_, v_x_3149_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_3151_, lean_object* v_x_3152_, lean_object* v_x_3153_){
_start:
{
uint8_t v_res_3154_; lean_object* v_r_3155_; 
v_res_3154_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8(v_00_u03b2_3151_, v_x_3152_, v_x_3153_);
lean_dec_ref(v_x_3153_);
lean_dec_ref(v_x_3152_);
v_r_3155_ = lean_box(v_res_3154_);
return v_r_3155_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12(lean_object* v_00_u03b2_3156_, lean_object* v_a_3157_, lean_object* v_x_3158_){
_start:
{
lean_object* v___x_3159_; 
v___x_3159_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___redArg(v_a_3157_, v_x_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12___boxed(lean_object* v_00_u03b2_3160_, lean_object* v_a_3161_, lean_object* v_x_3162_){
_start:
{
lean_object* v_res_3163_; 
v_res_3163_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__12(v_00_u03b2_3160_, v_a_3161_, v_x_3162_);
lean_dec(v_x_3162_);
lean_dec(v_a_3161_);
return v_res_3163_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19(lean_object* v_00_u03b4_3164_, lean_object* v_t_3165_, lean_object* v_k_3166_){
_start:
{
lean_object* v___x_3167_; 
v___x_3167_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___redArg(v_t_3165_, v_k_3166_);
return v___x_3167_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19___boxed(lean_object* v_00_u03b4_3168_, lean_object* v_t_3169_, lean_object* v_k_3170_){
_start:
{
lean_object* v_res_3171_; 
v_res_3171_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__19(v_00_u03b4_3168_, v_t_3169_, v_k_3170_);
lean_dec(v_k_3170_);
lean_dec(v_t_3169_);
return v_res_3171_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14(lean_object* v_00_u03b2_3172_, lean_object* v_x_3173_, size_t v_x_3174_, lean_object* v_x_3175_){
_start:
{
uint8_t v___x_3176_; 
v___x_3176_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___redArg(v_x_3173_, v_x_3174_, v_x_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14___boxed(lean_object* v_00_u03b2_3177_, lean_object* v_x_3178_, lean_object* v_x_3179_, lean_object* v_x_3180_){
_start:
{
size_t v_x_49647__boxed_3181_; uint8_t v_res_3182_; lean_object* v_r_3183_; 
v_x_49647__boxed_3181_ = lean_unbox_usize(v_x_3179_);
lean_dec(v_x_3179_);
v_res_3182_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14(v_00_u03b2_3177_, v_x_3178_, v_x_49647__boxed_3181_, v_x_3180_);
lean_dec_ref(v_x_3180_);
lean_dec_ref(v_x_3178_);
v_r_3183_ = lean_box(v_res_3182_);
return v_r_3183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22(lean_object* v_givenName_3184_, lean_object* v_auxDeclToFullName_3185_, lean_object* v___x_3186_, lean_object* v_givenNameView_3187_, lean_object* v_as_3188_, lean_object* v_i_3189_, lean_object* v_a_3190_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___redArg(v_givenName_3184_, v_auxDeclToFullName_3185_, v___x_3186_, v_givenNameView_3187_, v_as_3188_, v_i_3189_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22___boxed(lean_object* v_givenName_3192_, lean_object* v_auxDeclToFullName_3193_, lean_object* v___x_3194_, lean_object* v_givenNameView_3195_, lean_object* v_as_3196_, lean_object* v_i_3197_, lean_object* v_a_3198_){
_start:
{
lean_object* v_res_3199_; 
v_res_3199_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__22(v_givenName_3192_, v_auxDeclToFullName_3193_, v___x_3194_, v_givenNameView_3195_, v_as_3196_, v_i_3197_, v_a_3198_);
lean_dec_ref(v_as_3196_);
lean_dec(v_auxDeclToFullName_3193_);
lean_dec(v_givenName_3192_);
return v_res_3199_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25(lean_object* v_localDecl_x3f_3200_, lean_object* v_givenName_3201_, lean_object* v_as_3202_, lean_object* v_i_3203_, lean_object* v_a_3204_){
_start:
{
lean_object* v___x_3205_; 
v___x_3205_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___redArg(v_localDecl_x3f_3200_, v_givenName_3201_, v_as_3202_, v_i_3203_);
return v___x_3205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25___boxed(lean_object* v_localDecl_x3f_3206_, lean_object* v_givenName_3207_, lean_object* v_as_3208_, lean_object* v_i_3209_, lean_object* v_a_3210_){
_start:
{
lean_object* v_res_3211_; 
v_res_3211_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__25(v_localDecl_x3f_3206_, v_givenName_3207_, v_as_3208_, v_i_3209_, v_a_3210_);
lean_dec_ref(v_as_3208_);
lean_dec(v_givenName_3207_);
lean_dec(v_localDecl_x3f_3206_);
return v_res_3211_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32(lean_object* v_n_u2080_3212_, lean_object* v_filter_3213_, lean_object* v_view_x3f_3214_, lean_object* v_inst_3215_, lean_object* v_R_3216_, lean_object* v_a_3217_, lean_object* v_b_3218_, lean_object* v_c_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_){
_start:
{
lean_object* v___x_3225_; 
v___x_3225_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___redArg(v_n_u2080_3212_, v_filter_3213_, v_view_x3f_3214_, v_a_3217_, v_b_3218_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32___boxed(lean_object* v_n_u2080_3226_, lean_object* v_filter_3227_, lean_object* v_view_x3f_3228_, lean_object* v_inst_3229_, lean_object* v_R_3230_, lean_object* v_a_3231_, lean_object* v_b_3232_, lean_object* v_c_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_){
_start:
{
lean_object* v_res_3239_; 
v_res_3239_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__24_spec__32(v_n_u2080_3226_, v_filter_3227_, v_view_x3f_3228_, v_inst_3229_, v_R_3230_, v_a_3231_, v_b_3232_, v_c_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_);
lean_dec(v___y_3237_);
lean_dec_ref(v___y_3236_);
lean_dec(v___y_3235_);
lean_dec_ref(v___y_3234_);
lean_dec(v_n_u2080_3226_);
return v_res_3239_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19(lean_object* v_00_u03b2_3240_, lean_object* v_keys_3241_, lean_object* v_vals_3242_, lean_object* v_heq_3243_, lean_object* v_i_3244_, lean_object* v_k_3245_){
_start:
{
uint8_t v___x_3246_; 
v___x_3246_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___redArg(v_keys_3241_, v_i_3244_, v_k_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19___boxed(lean_object* v_00_u03b2_3247_, lean_object* v_keys_3248_, lean_object* v_vals_3249_, lean_object* v_heq_3250_, lean_object* v_i_3251_, lean_object* v_k_3252_){
_start:
{
uint8_t v_res_3253_; lean_object* v_r_3254_; 
v_res_3253_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__8_spec__14_spec__19(v_00_u03b2_3247_, v_keys_3248_, v_vals_3249_, v_heq_3250_, v_i_3251_, v_k_3252_);
lean_dec_ref(v_k_3252_);
lean_dec_ref(v_vals_3249_);
lean_dec_ref(v_keys_3248_);
v_r_3254_ = lean_box(v_res_3253_);
return v_r_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26(lean_object* v_givenName_3255_, lean_object* v_auxDeclToFullName_3256_, lean_object* v___x_3257_, lean_object* v_givenNameView_3258_, lean_object* v_as_3259_, lean_object* v_i_3260_, lean_object* v_a_3261_){
_start:
{
lean_object* v___x_3262_; 
v___x_3262_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___redArg(v_givenName_3255_, v_auxDeclToFullName_3256_, v___x_3257_, v_givenNameView_3258_, v_as_3259_, v_i_3260_);
return v___x_3262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26___boxed(lean_object* v_givenName_3263_, lean_object* v_auxDeclToFullName_3264_, lean_object* v___x_3265_, lean_object* v_givenNameView_3266_, lean_object* v_as_3267_, lean_object* v_i_3268_, lean_object* v_a_3269_){
_start:
{
lean_object* v_res_3270_; 
v_res_3270_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__20_spec__23_spec__26(v_givenName_3263_, v_auxDeclToFullName_3264_, v___x_3265_, v_givenNameView_3266_, v_as_3267_, v_i_3268_, v_a_3269_);
lean_dec_ref(v_as_3267_);
lean_dec(v_auxDeclToFullName_3264_);
lean_dec(v_givenName_3263_);
return v_res_3270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30(lean_object* v_localDecl_x3f_3271_, lean_object* v_givenName_3272_, lean_object* v_as_3273_, lean_object* v_i_3274_, lean_object* v_a_3275_){
_start:
{
lean_object* v___x_3276_; 
v___x_3276_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___redArg(v_localDecl_x3f_3271_, v_givenName_3272_, v_as_3273_, v_i_3274_);
return v___x_3276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30___boxed(lean_object* v_localDecl_x3f_3277_, lean_object* v_givenName_3278_, lean_object* v_as_3279_, lean_object* v_i_3280_, lean_object* v_a_3281_){
_start:
{
lean_object* v_res_3282_; 
v_res_3282_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__21_spec__26_spec__30(v_localDecl_x3f_3277_, v_givenName_3278_, v_as_3279_, v_i_3280_, v_a_3281_);
lean_dec_ref(v_as_3279_);
lean_dec(v_givenName_3278_);
lean_dec(v_localDecl_x3f_3277_);
return v_res_3282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39(lean_object* v_opt_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
lean_object* v___x_3289_; 
v___x_3289_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___redArg(v_opt_3283_, v___y_3286_);
return v___x_3289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39___boxed(lean_object* v_opt_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_){
_start:
{
lean_object* v_res_3296_; 
v_res_3296_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__39(v_opt_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec_ref(v___y_3291_);
lean_dec_ref(v_opt_3290_);
return v_res_3296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45(lean_object* v_opt_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___redArg(v_opt_3297_, v___y_3300_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45___boxed(lean_object* v_opt_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14_spec__27_spec__36_spec__42_spec__45(v_opt_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_);
lean_dec(v___y_3308_);
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec_ref(v_opt_3304_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg___lam__0(lean_object* v_declName_3311_, lean_object* v_entry_3312_, lean_object* v_inst_3313_, lean_object* v_inst_3314_, lean_object* v_inst_3315_, lean_object* v_env_3316_){
_start:
{
lean_object* v___x_3317_; lean_object* v___x_3318_; 
v___x_3317_ = l_Lean_Linter_deprecatedAttr;
v___x_3318_ = l_Lean_ParametricAttribute_setParam___redArg(v___x_3317_, v_env_3316_, v_declName_3311_, v_entry_3312_);
if (lean_obj_tag(v___x_3318_) == 0)
{
lean_object* v_a_3319_; lean_object* v___x_3321_; uint8_t v_isShared_3322_; uint8_t v_isSharedCheck_3328_; 
lean_dec_ref(v_inst_3315_);
v_a_3319_ = lean_ctor_get(v___x_3318_, 0);
v_isSharedCheck_3328_ = !lean_is_exclusive(v___x_3318_);
if (v_isSharedCheck_3328_ == 0)
{
v___x_3321_ = v___x_3318_;
v_isShared_3322_ = v_isSharedCheck_3328_;
goto v_resetjp_3320_;
}
else
{
lean_inc(v_a_3319_);
lean_dec(v___x_3318_);
v___x_3321_ = lean_box(0);
v_isShared_3322_ = v_isSharedCheck_3328_;
goto v_resetjp_3320_;
}
v_resetjp_3320_:
{
lean_object* v___x_3324_; 
if (v_isShared_3322_ == 0)
{
lean_ctor_set_tag(v___x_3321_, 3);
v___x_3324_ = v___x_3321_;
goto v_reusejp_3323_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v_a_3319_);
v___x_3324_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3323_;
}
v_reusejp_3323_:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3325_ = l_Lean_MessageData_ofFormat(v___x_3324_);
v___x_3326_ = l_Lean_throwError___redArg(v_inst_3313_, v_inst_3314_, v___x_3325_);
return v___x_3326_;
}
}
}
else
{
lean_object* v_a_3329_; lean_object* v___x_3330_; 
lean_dec_ref(v_inst_3314_);
lean_dec_ref(v_inst_3313_);
v_a_3329_ = lean_ctor_get(v___x_3318_, 0);
lean_inc(v_a_3329_);
lean_dec_ref_known(v___x_3318_, 1);
v___x_3330_ = l_Lean_setEnv___redArg(v_inst_3315_, v_a_3329_);
return v___x_3330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg(lean_object* v_inst_3331_, lean_object* v_inst_3332_, lean_object* v_inst_3333_, lean_object* v_declName_3334_, lean_object* v_entry_3335_){
_start:
{
lean_object* v_toBind_3336_; lean_object* v_getEnv_3337_; lean_object* v___f_3338_; lean_object* v___x_3339_; 
v_toBind_3336_ = lean_ctor_get(v_inst_3331_, 1);
lean_inc(v_toBind_3336_);
v_getEnv_3337_ = lean_ctor_get(v_inst_3332_, 0);
lean_inc(v_getEnv_3337_);
v___f_3338_ = lean_alloc_closure((void*)(l_Lean_Linter_setDeprecated___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3338_, 0, v_declName_3334_);
lean_closure_set(v___f_3338_, 1, v_entry_3335_);
lean_closure_set(v___f_3338_, 2, v_inst_3331_);
lean_closure_set(v___f_3338_, 3, v_inst_3333_);
lean_closure_set(v___f_3338_, 4, v_inst_3332_);
v___x_3339_ = lean_apply_4(v_toBind_3336_, lean_box(0), lean_box(0), v_getEnv_3337_, v___f_3338_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated(lean_object* v_m_3340_, lean_object* v_inst_3341_, lean_object* v_inst_3342_, lean_object* v_inst_3343_, lean_object* v_declName_3344_, lean_object* v_entry_3345_){
_start:
{
lean_object* v___x_3346_; 
v___x_3346_ = l_Lean_Linter_setDeprecated___redArg(v_inst_3341_, v_inst_3342_, v_inst_3343_, v_declName_3344_, v_entry_3345_);
return v___x_3346_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_isDeprecated(lean_object* v_env_3347_, lean_object* v_declName_3348_){
_start:
{
lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3349_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3350_ = l_Lean_Linter_deprecatedAttr;
v___x_3351_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3347_, v_declName_3348_);
v___x_3352_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3349_, v___x_3350_, v_env_3347_, v_declName_3348_, v___x_3351_);
lean_dec(v___x_3351_);
if (lean_obj_tag(v___x_3352_) == 0)
{
uint8_t v___x_3353_; 
v___x_3353_ = 0;
return v___x_3353_;
}
else
{
uint8_t v___x_3354_; 
lean_dec_ref_known(v___x_3352_, 1);
v___x_3354_ = 1;
return v___x_3354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_isDeprecated___boxed(lean_object* v_env_3355_, lean_object* v_declName_3356_){
_start:
{
uint8_t v_res_3357_; lean_object* v_r_3358_; 
v_res_3357_ = l_Lean_Linter_isDeprecated(v_env_3355_, v_declName_3356_);
v_r_3358_ = lean_box(v_res_3357_);
return v_r_3358_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning___lam__0(lean_object* v_x_3359_){
_start:
{
lean_object* v___x_3360_; uint8_t v___x_3361_; 
v___x_3360_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3361_ = lean_name_eq(v_x_3359_, v___x_3360_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___lam__0___boxed(lean_object* v_x_3362_){
_start:
{
uint8_t v_res_3363_; lean_object* v_r_3364_; 
v_res_3363_ = l_Lean_MessageData_isDeprecationWarning___lam__0(v_x_3362_);
lean_dec(v_x_3362_);
v_r_3364_ = lean_box(v_res_3363_);
return v_r_3364_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object* v_msg_3366_){
_start:
{
lean_object* v___f_3367_; uint8_t v___x_3368_; 
v___f_3367_ = ((lean_object*)(l_Lean_MessageData_isDeprecationWarning___closed__0));
v___x_3368_ = l_Lean_MessageData_hasTag(v___f_3367_, v_msg_3366_);
return v___x_3368_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___boxed(lean_object* v_msg_3369_){
_start:
{
uint8_t v_res_3370_; lean_object* v_r_3371_; 
v_res_3370_ = l_Lean_MessageData_isDeprecationWarning(v_msg_3369_);
v_r_3371_ = lean_box(v_res_3370_);
return v_r_3371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName(lean_object* v_env_3372_, lean_object* v_declName_3373_){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3374_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3375_ = l_Lean_Linter_deprecatedAttr;
v___x_3376_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3372_, v_declName_3373_);
v___x_3377_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3374_, v___x_3375_, v_env_3372_, v_declName_3373_, v___x_3376_);
lean_dec(v___x_3376_);
if (lean_obj_tag(v___x_3377_) == 0)
{
lean_object* v___x_3378_; 
v___x_3378_ = lean_box(0);
return v___x_3378_;
}
else
{
lean_object* v_val_3379_; lean_object* v_newName_x3f_3380_; 
v_val_3379_ = lean_ctor_get(v___x_3377_, 0);
lean_inc(v_val_3379_);
lean_dec_ref_known(v___x_3377_, 1);
v_newName_x3f_3380_ = lean_ctor_get(v_val_3379_, 0);
lean_inc(v_newName_x3f_3380_);
lean_dec(v_val_3379_);
return v_newName_x3f_3380_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl(lean_object* v_x_3381_){
_start:
{
lean_object* v___x_3382_; 
v___x_3382_ = lean_obj_tag_nat(v_x_3381_);
return v___x_3382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl___boxed(lean_object* v_x_3383_){
_start:
{
lean_object* v_res_3384_; 
v_res_3384_ = l_Lean_Linter_DeprecationHint_ctorIdx___impl(v_x_3383_);
lean_dec(v_x_3383_);
return v_res_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___redArg(lean_object* v_t_3385_, lean_object* v_k_3386_){
_start:
{
if (lean_obj_tag(v_t_3385_) == 2)
{
lean_object* v_mk_3387_; lean_object* v___x_3388_; 
v_mk_3387_ = lean_ctor_get(v_t_3385_, 0);
lean_inc_ref(v_mk_3387_);
lean_dec_ref_known(v_t_3385_, 1);
v___x_3388_ = lean_apply_1(v_k_3386_, v_mk_3387_);
return v___x_3388_;
}
else
{
lean_dec(v_t_3385_);
return v_k_3386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim(lean_object* v_motive_3389_, lean_object* v_ctorIdx_3390_, lean_object* v_t_3391_, lean_object* v_h_3392_, lean_object* v_k_3393_){
_start:
{
lean_object* v___x_3394_; 
v___x_3394_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3391_, v_k_3393_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___boxed(lean_object* v_motive_3395_, lean_object* v_ctorIdx_3396_, lean_object* v_t_3397_, lean_object* v_h_3398_, lean_object* v_k_3399_){
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l_Lean_Linter_DeprecationHint_ctorElim(v_motive_3395_, v_ctorIdx_3396_, v_t_3397_, v_h_3398_, v_k_3399_);
lean_dec(v_ctorIdx_3396_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim___redArg(lean_object* v_t_3401_, lean_object* v_none_3402_){
_start:
{
lean_object* v___x_3403_; 
v___x_3403_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3401_, v_none_3402_);
return v___x_3403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim(lean_object* v_motive_3404_, lean_object* v_t_3405_, lean_object* v_h_3406_, lean_object* v_none_3407_){
_start:
{
lean_object* v___x_3408_; 
v___x_3408_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3405_, v_none_3407_);
return v___x_3408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim___redArg(lean_object* v_t_3409_, lean_object* v_ident_3410_){
_start:
{
lean_object* v___x_3411_; 
v___x_3411_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3409_, v_ident_3410_);
return v___x_3411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim(lean_object* v_motive_3412_, lean_object* v_t_3413_, lean_object* v_h_3414_, lean_object* v_ident_3415_){
_start:
{
lean_object* v___x_3416_; 
v___x_3416_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3413_, v_ident_3415_);
return v___x_3416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim___redArg(lean_object* v_t_3417_, lean_object* v_custom_3418_){
_start:
{
lean_object* v___x_3419_; 
v___x_3419_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3417_, v_custom_3418_);
return v___x_3419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim(lean_object* v_motive_3420_, lean_object* v_t_3421_, lean_object* v_h_3422_, lean_object* v_custom_3423_){
_start:
{
lean_object* v___x_3424_; 
v___x_3424_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3421_, v_custom_3423_);
return v___x_3424_;
}
}
static lean_object* _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1(void){
_start:
{
lean_object* v___x_3426_; lean_object* v___x_3427_; 
v___x_3426_ = ((lean_object*)(l_Lean_Linter_mkReplacementHint___redArg___closed__0));
v___x_3427_ = l_Lean_stringToMessageData(v___x_3426_);
return v___x_3427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg(lean_object* v_ref_3428_, lean_object* v_replacement_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_){
_start:
{
uint8_t v___x_3433_; lean_object* v___x_3434_; 
v___x_3433_ = 1;
v___x_3434_ = l_Lean_Syntax_getRange_x3f(v_ref_3428_, v___x_3433_);
if (lean_obj_tag(v___x_3434_) == 0)
{
lean_object* v___x_3435_; lean_object* v___x_3436_; 
lean_dec_ref(v_replacement_3429_);
lean_dec(v_ref_3428_);
v___x_3435_ = l_Lean_MessageData_nil;
v___x_3436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3436_, 0, v___x_3435_);
return v___x_3436_;
}
else
{
lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3454_; 
v_isSharedCheck_3454_ = !lean_is_exclusive(v___x_3434_);
if (v_isSharedCheck_3454_ == 0)
{
lean_object* v_unused_3455_; 
v_unused_3455_ = lean_ctor_get(v___x_3434_, 0);
lean_dec(v_unused_3455_);
v___x_3438_ = v___x_3434_;
v_isShared_3439_ = v_isSharedCheck_3454_;
goto v_resetjp_3437_;
}
else
{
lean_dec(v___x_3434_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3454_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; uint8_t v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3450_; 
v___x_3440_ = lean_obj_once(&l_Lean_Linter_mkReplacementHint___redArg___closed__1, &l_Lean_Linter_mkReplacementHint___redArg___closed__1_once, _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1);
v___x_3441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3441_, 0, v_replacement_3429_);
v___x_3442_ = lean_box(0);
v___x_3443_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3443_, 0, v___x_3441_);
lean_ctor_set(v___x_3443_, 1, v___x_3442_);
lean_ctor_set(v___x_3443_, 2, v___x_3442_);
lean_ctor_set(v___x_3443_, 3, v___x_3442_);
lean_ctor_set(v___x_3443_, 4, v___x_3442_);
lean_ctor_set(v___x_3443_, 5, v___x_3442_);
v___x_3444_ = 0;
v___x_3445_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3445_, 0, v___x_3443_);
lean_ctor_set(v___x_3445_, 1, v___x_3442_);
lean_ctor_set(v___x_3445_, 2, v___x_3442_);
lean_ctor_set_uint8(v___x_3445_, sizeof(void*)*3, v___x_3444_);
v___x_3446_ = lean_unsigned_to_nat(1u);
v___x_3447_ = lean_mk_empty_array_with_capacity(v___x_3446_);
v___x_3448_ = lean_array_push(v___x_3447_, v___x_3445_);
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 0, v_ref_3428_);
v___x_3450_ = v___x_3438_;
goto v_reusejp_3449_;
}
else
{
lean_object* v_reuseFailAlloc_3453_; 
v_reuseFailAlloc_3453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3453_, 0, v_ref_3428_);
v___x_3450_ = v_reuseFailAlloc_3453_;
goto v_reusejp_3449_;
}
v_reusejp_3449_:
{
uint8_t v___x_3451_; lean_object* v___x_3452_; 
v___x_3451_ = 0;
v___x_3452_ = l_Lean_MessageData_hint(v___x_3440_, v___x_3448_, v___x_3450_, v___x_3442_, v___x_3451_, v_a_3430_, v_a_3431_);
lean_dec_ref(v___x_3448_);
return v___x_3452_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object* v_ref_3456_, lean_object* v_replacement_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3456_, v_replacement_3457_, v_a_3458_, v_a_3459_);
lean_dec(v_a_3459_);
lean_dec_ref(v_a_3458_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint(lean_object* v_ref_3462_, lean_object* v_replacement_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_){
_start:
{
lean_object* v___x_3469_; 
v___x_3469_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3462_, v_replacement_3463_, v_a_3466_, v_a_3467_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object* v_ref_3470_, lean_object* v_replacement_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_){
_start:
{
lean_object* v_res_3477_; 
v_res_3477_ = l_Lean_Linter_mkReplacementHint(v_ref_3470_, v_replacement_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_);
lean_dec(v_a_3475_);
lean_dec_ref(v_a_3474_);
lean_dec(v_a_3473_);
lean_dec_ref(v_a_3472_);
return v_res_3477_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object* v_x_3478_, lean_object* v_x_3479_){
_start:
{
if (lean_obj_tag(v_x_3478_) == 0)
{
if (lean_obj_tag(v_x_3479_) == 0)
{
uint8_t v___x_3480_; 
v___x_3480_ = 1;
return v___x_3480_;
}
else
{
uint8_t v___x_3481_; 
v___x_3481_ = 0;
return v___x_3481_;
}
}
else
{
if (lean_obj_tag(v_x_3479_) == 0)
{
uint8_t v___x_3482_; 
v___x_3482_ = 0;
return v___x_3482_;
}
else
{
lean_object* v_head_3483_; lean_object* v_tail_3484_; lean_object* v_head_3485_; lean_object* v_tail_3486_; uint8_t v___x_3487_; 
v_head_3483_ = lean_ctor_get(v_x_3478_, 0);
v_tail_3484_ = lean_ctor_get(v_x_3478_, 1);
v_head_3485_ = lean_ctor_get(v_x_3479_, 0);
v_tail_3486_ = lean_ctor_get(v_x_3479_, 1);
v___x_3487_ = lean_string_dec_eq(v_head_3483_, v_head_3485_);
if (v___x_3487_ == 0)
{
return v___x_3487_;
}
else
{
v_x_3478_ = v_tail_3484_;
v_x_3479_ = v_tail_3486_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object* v_x_3489_, lean_object* v_x_3490_){
_start:
{
uint8_t v_res_3491_; lean_object* v_r_3492_; 
v_res_3491_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_x_3489_, v_x_3490_);
lean_dec(v_x_3490_);
lean_dec(v_x_3489_);
v_r_3492_ = lean_box(v_res_3491_);
return v_r_3492_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object* v_x_3493_, lean_object* v_x_3494_){
_start:
{
if (lean_obj_tag(v_x_3493_) == 0)
{
if (lean_obj_tag(v_x_3494_) == 0)
{
uint8_t v___x_3495_; 
v___x_3495_ = 1;
return v___x_3495_;
}
else
{
uint8_t v___x_3496_; 
v___x_3496_ = 0;
return v___x_3496_;
}
}
else
{
if (lean_obj_tag(v_x_3494_) == 0)
{
uint8_t v___x_3497_; 
v___x_3497_ = 0;
return v___x_3497_;
}
else
{
lean_object* v_head_3498_; lean_object* v_head_3499_; lean_object* v_tail_3500_; lean_object* v_tail_3501_; lean_object* v_fst_3502_; lean_object* v_snd_3503_; lean_object* v_fst_3504_; lean_object* v_snd_3505_; uint8_t v___x_3506_; 
v_head_3498_ = lean_ctor_get(v_x_3493_, 0);
v_head_3499_ = lean_ctor_get(v_x_3494_, 0);
v_tail_3500_ = lean_ctor_get(v_x_3493_, 1);
v_tail_3501_ = lean_ctor_get(v_x_3494_, 1);
v_fst_3502_ = lean_ctor_get(v_head_3498_, 0);
v_snd_3503_ = lean_ctor_get(v_head_3498_, 1);
v_fst_3504_ = lean_ctor_get(v_head_3499_, 0);
v_snd_3505_ = lean_ctor_get(v_head_3499_, 1);
v___x_3506_ = lean_name_eq(v_fst_3502_, v_fst_3504_);
if (v___x_3506_ == 0)
{
return v___x_3506_;
}
else
{
uint8_t v___x_3507_; 
v___x_3507_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_snd_3503_, v_snd_3505_);
if (v___x_3507_ == 0)
{
return v___x_3507_;
}
else
{
v_x_3493_ = v_tail_3500_;
v_x_3494_ = v_tail_3501_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object* v_x_3509_, lean_object* v_x_3510_){
_start:
{
uint8_t v_res_3511_; lean_object* v_r_3512_; 
v_res_3511_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_x_3509_, v_x_3510_);
lean_dec(v_x_3510_);
lean_dec(v_x_3509_);
v_r_3512_ = lean_box(v_res_3511_);
return v_r_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint(lean_object* v_declName_3513_, lean_object* v_newName_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_, lean_object* v_a_3518_){
_start:
{
lean_object* v_ref_3520_; 
v_ref_3520_ = lean_ctor_get(v_a_3517_, 2);
if (lean_obj_tag(v_ref_3520_) == 3)
{
lean_object* v_val_3521_; uint8_t v___x_3522_; 
v_val_3521_ = lean_ctor_get(v_ref_3520_, 2);
v___x_3522_ = l_Lean_Name_hasMacroScopes(v_val_3521_);
if (v___x_3522_ == 0)
{
uint8_t v___x_3523_; lean_object* v___x_3524_; 
v___x_3523_ = 1;
lean_inc(v_val_3521_);
v___x_3524_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28(v_val_3521_, v___x_3523_, v_a_3515_, v_a_3516_, v_a_3517_, v_a_3518_);
if (lean_obj_tag(v___x_3524_) == 0)
{
lean_object* v_a_3525_; lean_object* v___x_3527_; uint8_t v_isShared_3528_; uint8_t v_isSharedCheck_3558_; 
v_a_3525_ = lean_ctor_get(v___x_3524_, 0);
v_isSharedCheck_3558_ = !lean_is_exclusive(v___x_3524_);
if (v_isSharedCheck_3558_ == 0)
{
v___x_3527_ = v___x_3524_;
v_isShared_3528_ = v_isSharedCheck_3558_;
goto v_resetjp_3526_;
}
else
{
lean_inc(v_a_3525_);
lean_dec(v___x_3524_);
v___x_3527_ = lean_box(0);
v_isShared_3528_ = v_isSharedCheck_3558_;
goto v_resetjp_3526_;
}
v_resetjp_3526_:
{
lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; uint8_t v___x_3532_; 
v___x_3529_ = lean_box(0);
v___x_3530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3530_, 0, v_declName_3513_);
lean_ctor_set(v___x_3530_, 1, v___x_3529_);
v___x_3531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3531_, 0, v___x_3530_);
lean_ctor_set(v___x_3531_, 1, v___x_3529_);
v___x_3532_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_a_3525_, v___x_3531_);
lean_dec_ref_known(v___x_3531_, 2);
lean_dec(v_a_3525_);
if (v___x_3532_ == 0)
{
lean_object* v___x_3533_; lean_object* v___x_3535_; 
lean_dec(v_newName_3514_);
v___x_3533_ = l_Lean_MessageData_nil;
if (v_isShared_3528_ == 0)
{
lean_ctor_set(v___x_3527_, 0, v___x_3533_);
v___x_3535_ = v___x_3527_;
goto v_reusejp_3534_;
}
else
{
lean_object* v_reuseFailAlloc_3536_; 
v_reuseFailAlloc_3536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3536_, 0, v___x_3533_);
v___x_3535_ = v_reuseFailAlloc_3536_;
goto v_reusejp_3534_;
}
v_reusejp_3534_:
{
return v___x_3535_;
}
}
else
{
lean_object* v___x_3537_; 
lean_del_object(v___x_3527_);
v___x_3537_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v_newName_3514_, v___x_3522_, v_a_3515_, v_a_3516_, v_a_3517_, v_a_3518_);
if (lean_obj_tag(v___x_3537_) == 0)
{
lean_object* v_a_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3549_; 
v_a_3538_ = lean_ctor_get(v___x_3537_, 0);
v_isSharedCheck_3549_ = !lean_is_exclusive(v___x_3537_);
if (v_isSharedCheck_3549_ == 0)
{
v___x_3540_ = v___x_3537_;
v_isShared_3541_ = v_isSharedCheck_3549_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_a_3538_);
lean_dec(v___x_3537_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3549_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
if (lean_obj_tag(v_a_3538_) == 1)
{
lean_object* v_val_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
lean_del_object(v___x_3540_);
v_val_3542_ = lean_ctor_get(v_a_3538_, 0);
lean_inc(v_val_3542_);
lean_dec_ref_known(v_a_3538_, 1);
v___x_3543_ = l_Lean_Name_toString(v_val_3542_, v___x_3523_);
lean_inc_ref(v_ref_3520_);
v___x_3544_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3520_, v___x_3543_, v_a_3517_, v_a_3518_);
return v___x_3544_;
}
else
{
lean_object* v___x_3545_; lean_object* v___x_3547_; 
lean_dec(v_a_3538_);
v___x_3545_ = l_Lean_MessageData_nil;
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 0, v___x_3545_);
v___x_3547_ = v___x_3540_;
goto v_reusejp_3546_;
}
else
{
lean_object* v_reuseFailAlloc_3548_; 
v_reuseFailAlloc_3548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3548_, 0, v___x_3545_);
v___x_3547_ = v_reuseFailAlloc_3548_;
goto v_reusejp_3546_;
}
v_reusejp_3546_:
{
return v___x_3547_;
}
}
}
}
else
{
lean_object* v_a_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3557_; 
v_a_3550_ = lean_ctor_get(v___x_3537_, 0);
v_isSharedCheck_3557_ = !lean_is_exclusive(v___x_3537_);
if (v_isSharedCheck_3557_ == 0)
{
v___x_3552_ = v___x_3537_;
v_isShared_3553_ = v_isSharedCheck_3557_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_a_3550_);
lean_dec(v___x_3537_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3557_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v___x_3555_; 
if (v_isShared_3553_ == 0)
{
v___x_3555_ = v___x_3552_;
goto v_reusejp_3554_;
}
else
{
lean_object* v_reuseFailAlloc_3556_; 
v_reuseFailAlloc_3556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3556_, 0, v_a_3550_);
v___x_3555_ = v_reuseFailAlloc_3556_;
goto v_reusejp_3554_;
}
v_reusejp_3554_:
{
return v___x_3555_;
}
}
}
}
}
}
else
{
lean_object* v_a_3559_; lean_object* v___x_3561_; uint8_t v_isShared_3562_; uint8_t v_isSharedCheck_3566_; 
lean_dec(v_newName_3514_);
lean_dec(v_declName_3513_);
v_a_3559_ = lean_ctor_get(v___x_3524_, 0);
v_isSharedCheck_3566_ = !lean_is_exclusive(v___x_3524_);
if (v_isSharedCheck_3566_ == 0)
{
v___x_3561_ = v___x_3524_;
v_isShared_3562_ = v_isSharedCheck_3566_;
goto v_resetjp_3560_;
}
else
{
lean_inc(v_a_3559_);
lean_dec(v___x_3524_);
v___x_3561_ = lean_box(0);
v_isShared_3562_ = v_isSharedCheck_3566_;
goto v_resetjp_3560_;
}
v_resetjp_3560_:
{
lean_object* v___x_3564_; 
if (v_isShared_3562_ == 0)
{
v___x_3564_ = v___x_3561_;
goto v_reusejp_3563_;
}
else
{
lean_object* v_reuseFailAlloc_3565_; 
v_reuseFailAlloc_3565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3565_, 0, v_a_3559_);
v___x_3564_ = v_reuseFailAlloc_3565_;
goto v_reusejp_3563_;
}
v_reusejp_3563_:
{
return v___x_3564_;
}
}
}
}
else
{
lean_object* v___x_3567_; lean_object* v___x_3568_; 
lean_dec(v_newName_3514_);
lean_dec(v_declName_3513_);
v___x_3567_ = l_Lean_MessageData_nil;
v___x_3568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3568_, 0, v___x_3567_);
return v___x_3568_;
}
}
else
{
lean_object* v___x_3569_; lean_object* v___x_3570_; 
lean_dec(v_newName_3514_);
lean_dec(v_declName_3513_);
v___x_3569_ = l_Lean_MessageData_nil;
v___x_3570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3570_, 0, v___x_3569_);
return v___x_3570_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object* v_declName_3571_, lean_object* v_newName_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_, lean_object* v_a_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_){
_start:
{
lean_object* v_res_3578_; 
v_res_3578_ = l_Lean_Linter_mkIdentHint(v_declName_3571_, v_newName_3572_, v_a_3573_, v_a_3574_, v_a_3575_, v_a_3576_);
lean_dec(v_a_3576_);
lean_dec_ref(v_a_3575_);
lean_dec(v_a_3574_);
lean_dec_ref(v_a_3573_);
return v_res_3578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object* v_a_3579_, lean_object* v_b_3580_){
_start:
{
lean_object* v_countdown_3581_; lean_object* v_inner_3582_; lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3605_; 
v_countdown_3581_ = lean_ctor_get(v_a_3579_, 0);
v_inner_3582_ = lean_ctor_get(v_a_3579_, 1);
v_isSharedCheck_3605_ = !lean_is_exclusive(v_a_3579_);
if (v_isSharedCheck_3605_ == 0)
{
v___x_3584_ = v_a_3579_;
v_isShared_3585_ = v_isSharedCheck_3605_;
goto v_resetjp_3583_;
}
else
{
lean_inc(v_inner_3582_);
lean_inc(v_countdown_3581_);
lean_dec(v_a_3579_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3605_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v___x_3586_; lean_object* v_it_3588_; lean_object* v_out_3589_; uint8_t v___x_3596_; 
v___x_3586_ = lean_unsigned_to_nat(1u);
v___x_3596_ = lean_nat_dec_eq(v_countdown_3581_, v___x_3586_);
if (v___x_3596_ == 0)
{
switch(lean_obj_tag(v_inner_3582_))
{
case 0:
{
lean_del_object(v___x_3584_);
lean_dec(v_countdown_3581_);
return v_b_3580_;
}
case 1:
{
lean_object* v_pre_3597_; lean_object* v_str_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
v_pre_3597_ = lean_ctor_get(v_inner_3582_, 0);
lean_inc(v_pre_3597_);
v_str_3598_ = lean_ctor_get(v_inner_3582_, 1);
lean_inc_ref(v_str_3598_);
lean_dec_ref_known(v_inner_3582_, 2);
v___x_3599_ = lean_box(0);
v___x_3600_ = l_Lean_Name_str___override(v___x_3599_, v_str_3598_);
v_it_3588_ = v_pre_3597_;
v_out_3589_ = v___x_3600_;
goto v___jp_3587_;
}
default: 
{
lean_object* v_pre_3601_; lean_object* v_i_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
v_pre_3601_ = lean_ctor_get(v_inner_3582_, 0);
lean_inc(v_pre_3601_);
v_i_3602_ = lean_ctor_get(v_inner_3582_, 1);
lean_inc(v_i_3602_);
lean_dec_ref_known(v_inner_3582_, 2);
v___x_3603_ = lean_box(0);
v___x_3604_ = l_Lean_Name_num___override(v___x_3603_, v_i_3602_);
v_it_3588_ = v_pre_3601_;
v_out_3589_ = v___x_3604_;
goto v___jp_3587_;
}
}
}
else
{
lean_del_object(v___x_3584_);
lean_dec(v_inner_3582_);
lean_dec(v_countdown_3581_);
return v_b_3580_;
}
v___jp_3587_:
{
lean_object* v___x_3590_; lean_object* v___x_3592_; 
v___x_3590_ = lean_nat_sub(v_countdown_3581_, v___x_3586_);
lean_dec(v_countdown_3581_);
if (v_isShared_3585_ == 0)
{
lean_ctor_set(v___x_3584_, 1, v_it_3588_);
lean_ctor_set(v___x_3584_, 0, v___x_3590_);
v___x_3592_ = v___x_3584_;
goto v_reusejp_3591_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v___x_3590_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v_it_3588_);
v___x_3592_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3591_;
}
v_reusejp_3591_:
{
lean_object* v___x_3593_; 
v___x_3593_ = lean_array_push(v_b_3580_, v_out_3589_);
v_a_3579_ = v___x_3592_;
v_b_3580_ = v___x_3593_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object* v_o_3606_, lean_object* v___y_3607_){
_start:
{
lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v_env_3611_; lean_object* v___x_3612_; lean_object* v_toEnvExtension_3613_; lean_object* v_asyncMode_3614_; lean_object* v___x_3615_; uint8_t v___x_3616_; lean_object* v___x_3617_; lean_object* v_merged_3618_; lean_object* v___x_3620_; uint8_t v_isShared_3621_; uint8_t v_isSharedCheck_3626_; 
v___x_3609_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_3610_ = lean_st_ref_get(v___y_3607_);
v_env_3611_ = lean_ctor_get(v___x_3610_, 0);
lean_inc_ref(v_env_3611_);
lean_dec(v___x_3610_);
v___x_3612_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_3613_ = lean_ctor_get(v___x_3612_, 0);
v_asyncMode_3614_ = lean_ctor_get(v_toEnvExtension_3613_, 2);
v___x_3615_ = lean_box(0);
v___x_3616_ = 0;
v___x_3617_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3609_, v___x_3612_, v_env_3611_, v_asyncMode_3614_, v___x_3615_, v___x_3616_);
v_merged_3618_ = lean_ctor_get(v___x_3617_, 0);
v_isSharedCheck_3626_ = !lean_is_exclusive(v___x_3617_);
if (v_isSharedCheck_3626_ == 0)
{
lean_object* v_unused_3627_; 
v_unused_3627_ = lean_ctor_get(v___x_3617_, 1);
lean_dec(v_unused_3627_);
v___x_3620_ = v___x_3617_;
v_isShared_3621_ = v_isSharedCheck_3626_;
goto v_resetjp_3619_;
}
else
{
lean_inc(v_merged_3618_);
lean_dec(v___x_3617_);
v___x_3620_ = lean_box(0);
v_isShared_3621_ = v_isSharedCheck_3626_;
goto v_resetjp_3619_;
}
v_resetjp_3619_:
{
lean_object* v___x_3623_; 
if (v_isShared_3621_ == 0)
{
lean_ctor_set(v___x_3620_, 1, v_merged_3618_);
lean_ctor_set(v___x_3620_, 0, v_o_3606_);
v___x_3623_ = v___x_3620_;
goto v_reusejp_3622_;
}
else
{
lean_object* v_reuseFailAlloc_3625_; 
v_reuseFailAlloc_3625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3625_, 0, v_o_3606_);
lean_ctor_set(v_reuseFailAlloc_3625_, 1, v_merged_3618_);
v___x_3623_ = v_reuseFailAlloc_3625_;
goto v_reusejp_3622_;
}
v_reusejp_3622_:
{
lean_object* v___x_3624_; 
v___x_3624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3624_, 0, v___x_3623_);
return v___x_3624_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object* v_o_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_){
_start:
{
lean_object* v_res_3631_; 
v_res_3631_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3628_, v___y_3629_);
lean_dec(v___y_3629_);
return v_res_3631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_){
_start:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; 
v___x_3637_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3634_);
v___x_3638_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v___x_3637_, v___y_3635_);
return v___x_3638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0___boxed(lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v_res_3644_; 
v_res_3644_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_);
lean_dec(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec_ref(v___y_3639_);
return v_res_3644_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__1(void){
_start:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3646_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__0));
v___x_3647_ = l_Lean_stringToMessageData(v___x_3646_);
return v___x_3647_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__3(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__2));
v___x_3650_ = l_Lean_stringToMessageData(v___x_3649_);
return v___x_3650_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__5(void){
_start:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3652_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__4));
v___x_3653_ = l_Lean_stringToMessageData(v___x_3652_);
return v___x_3653_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__7(void){
_start:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__6));
v___x_3656_ = l_Lean_stringToMessageData(v___x_3655_);
return v___x_3656_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__9(void){
_start:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3658_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__8));
v___x_3659_ = l_Lean_stringToMessageData(v___x_3658_);
return v___x_3659_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__11(void){
_start:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3662_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__10));
v___x_3663_ = l_Lean_MessageData_ofFormat(v___x_3662_);
return v___x_3663_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__13(void){
_start:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; 
v___x_3665_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__12));
v___x_3666_ = l_Lean_stringToMessageData(v___x_3665_);
return v___x_3666_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__15(void){
_start:
{
lean_object* v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__14));
v___x_3669_ = l_Lean_stringToMessageData(v___x_3668_);
return v___x_3669_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__17(void){
_start:
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__16));
v___x_3672_ = l_Lean_stringToMessageData(v___x_3671_);
return v___x_3672_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__19(void){
_start:
{
lean_object* v___x_3674_; lean_object* v___x_3675_; 
v___x_3674_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__18));
v___x_3675_ = l_Lean_stringToMessageData(v___x_3674_);
return v___x_3675_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__21(void){
_start:
{
lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3677_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__20));
v___x_3678_ = l_Lean_stringToMessageData(v___x_3677_);
return v___x_3678_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__23(void){
_start:
{
lean_object* v___x_3680_; lean_object* v___x_3681_; 
v___x_3680_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__22));
v___x_3681_ = l_Lean_stringToMessageData(v___x_3680_);
return v___x_3681_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__25(void){
_start:
{
lean_object* v___x_3683_; lean_object* v___x_3684_; 
v___x_3683_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__24));
v___x_3684_ = l_Lean_stringToMessageData(v___x_3683_);
return v___x_3684_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__27(void){
_start:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3686_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__26));
v___x_3687_ = l_Lean_stringToMessageData(v___x_3686_);
return v___x_3687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated(lean_object* v_declName_3688_, lean_object* v_hint_3689_, lean_object* v_a_3690_, lean_object* v_a_3691_, lean_object* v_a_3692_, lean_object* v_a_3693_){
_start:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v_a_3697_; lean_object* v___x_3699_; uint8_t v_isShared_3700_; uint8_t v_isSharedCheck_3895_; 
v___x_3695_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3696_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_3690_, v_a_3691_, v_a_3692_, v_a_3693_);
v_a_3697_ = lean_ctor_get(v___x_3696_, 0);
v_isSharedCheck_3895_ = !lean_is_exclusive(v___x_3696_);
if (v_isSharedCheck_3895_ == 0)
{
v___x_3699_ = v___x_3696_;
v_isShared_3700_ = v_isSharedCheck_3895_;
goto v_resetjp_3698_;
}
else
{
lean_inc(v_a_3697_);
lean_dec(v___x_3696_);
v___x_3699_ = lean_box(0);
v_isShared_3700_ = v_isSharedCheck_3895_;
goto v_resetjp_3698_;
}
v_resetjp_3698_:
{
lean_object* v___x_3701_; uint8_t v___x_3702_; lean_object* v_extraMsg_3704_; lean_object* v___y_3705_; lean_object* v___y_3706_; lean_object* v___y_3707_; lean_object* v___y_3708_; 
v___x_3701_ = l_Lean_Linter_linter_deprecated;
v___x_3702_ = l_Lean_Linter_getLinterValue(v___x_3701_, v_a_3697_);
lean_dec(v_a_3697_);
if (v___x_3702_ == 0)
{
lean_object* v___x_3718_; lean_object* v___x_3720_; 
lean_dec(v_hint_3689_);
lean_dec(v_declName_3688_);
v___x_3718_ = lean_box(0);
if (v_isShared_3700_ == 0)
{
lean_ctor_set(v___x_3699_, 0, v___x_3718_);
v___x_3720_ = v___x_3699_;
goto v_reusejp_3719_;
}
else
{
lean_object* v_reuseFailAlloc_3721_; 
v_reuseFailAlloc_3721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3721_, 0, v___x_3718_);
v___x_3720_ = v_reuseFailAlloc_3721_;
goto v_reusejp_3719_;
}
v_reusejp_3719_:
{
return v___x_3720_;
}
}
else
{
lean_object* v___x_3722_; lean_object* v_env_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; 
v___x_3722_ = lean_st_ref_get(v_a_3693_);
v_env_3723_ = lean_ctor_get(v___x_3722_, 0);
lean_inc_ref(v_env_3723_);
lean_dec(v___x_3722_);
v___x_3724_ = l_Lean_Linter_deprecatedAttr;
v___x_3725_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3723_, v_declName_3688_);
lean_inc(v_declName_3688_);
v___x_3726_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3695_, v___x_3724_, v_env_3723_, v_declName_3688_, v___x_3725_);
lean_dec(v___x_3725_);
if (lean_obj_tag(v___x_3726_) == 1)
{
lean_object* v_val_3727_; lean_object* v_text_x3f_3728_; 
lean_del_object(v___x_3699_);
v_val_3727_ = lean_ctor_get(v___x_3726_, 0);
lean_inc(v_val_3727_);
lean_dec_ref_known(v___x_3726_, 1);
v_text_x3f_3728_ = lean_ctor_get(v_val_3727_, 1);
if (lean_obj_tag(v_text_x3f_3728_) == 0)
{
lean_object* v_newName_x3f_3729_; 
v_newName_x3f_3729_ = lean_ctor_get(v_val_3727_, 0);
lean_inc(v_newName_x3f_3729_);
lean_dec(v_val_3727_);
if (lean_obj_tag(v_newName_x3f_3729_) == 0)
{
lean_object* v___x_3730_; 
lean_dec(v_hint_3689_);
v___x_3730_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v_extraMsg_3704_ = v___x_3730_;
v___y_3705_ = v_a_3690_;
v___y_3706_ = v_a_3691_;
v___y_3707_ = v_a_3692_;
v___y_3708_ = v_a_3693_;
goto v___jp_3703_;
}
else
{
lean_object* v_val_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v_env_3738_; lean_object* v___x_3739_; uint8_t v___x_3740_; lean_object* v___x_3741_; 
v_val_3731_ = lean_ctor_get(v_newName_x3f_3729_, 0);
lean_inc_n(v_val_3731_, 2);
lean_dec_ref_known(v_newName_x3f_3729_, 1);
v___x_3732_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__3, &l_Lean_Linter_checkDeprecated___closed__3_once, _init_l_Lean_Linter_checkDeprecated___closed__3);
v___x_3733_ = l_Lean_MessageData_ofConstName(v_val_3731_, v___x_3702_);
lean_inc_ref(v___x_3733_);
v___x_3734_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3734_, 0, v___x_3732_);
lean_ctor_set(v___x_3734_, 1, v___x_3733_);
v___x_3735_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3736_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3736_, 0, v___x_3734_);
lean_ctor_set(v___x_3736_, 1, v___x_3735_);
v___x_3737_ = lean_st_ref_get(v_a_3693_);
v_env_3738_ = lean_ctor_get(v___x_3737_, 0);
lean_inc_ref_n(v_env_3738_, 2);
lean_dec(v___x_3737_);
v___x_3739_ = l_Lean_Name_getPrefix(v_declName_3688_);
v___x_3740_ = 0;
lean_inc(v_declName_3688_);
v___x_3741_ = l_Lean_Environment_findConstVal_x3f(v_env_3738_, v_declName_3688_, v___x_3740_);
if (lean_obj_tag(v___x_3741_) == 1)
{
lean_object* v_val_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; 
v_val_3742_ = lean_ctor_get(v___x_3741_, 0);
lean_inc(v_val_3742_);
lean_dec_ref_known(v___x_3741_, 1);
v___x_3743_ = l_Lean_Name_getPrefix(v_val_3731_);
lean_inc(v_val_3731_);
lean_inc_ref(v_env_3738_);
v___x_3744_ = l_Lean_Environment_findConstVal_x3f(v_env_3738_, v_val_3731_, v___x_3740_);
if (lean_obj_tag(v___x_3744_) == 1)
{
lean_object* v_val_3745_; lean_object* v___x_3746_; 
v_val_3745_ = lean_ctor_get(v___x_3744_, 0);
lean_inc(v_val_3745_);
lean_dec_ref_known(v___x_3744_, 1);
v___x_3746_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_3742_, v_val_3745_, v_a_3690_, v_a_3691_, v_a_3692_, v_a_3693_);
if (lean_obj_tag(v___x_3746_) == 0)
{
lean_object* v_a_3747_; lean_object* v_msg_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v_msg_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; uint8_t v___x_3867_; 
v_a_3747_ = lean_ctor_get(v___x_3746_, 0);
lean_inc(v_a_3747_);
lean_dec_ref_known(v___x_3746_, 1);
v___x_3867_ = lean_unbox(v_a_3747_);
if (v___x_3867_ == 0)
{
lean_object* v_type_3868_; lean_object* v_type_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; 
v_type_3868_ = lean_ctor_get(v_val_3745_, 2);
lean_inc_ref(v_type_3868_);
lean_dec(v_val_3745_);
v_type_3869_ = lean_ctor_get(v_val_3742_, 2);
lean_inc_ref(v_type_3869_);
lean_dec(v_val_3742_);
v___x_3870_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3871_ = l_Lean_indentExpr(v_type_3868_);
v___x_3872_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3872_, 0, v___x_3870_);
lean_ctor_set(v___x_3872_, 1, v___x_3871_);
v___x_3873_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3874_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3874_, 0, v___x_3872_);
lean_ctor_set(v___x_3874_, 1, v___x_3873_);
v___x_3875_ = l_Lean_indentExpr(v_type_3869_);
v___x_3876_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3876_, 0, v___x_3874_);
lean_ctor_set(v___x_3876_, 1, v___x_3875_);
v___x_3877_ = l_Lean_MessageData_note(v___x_3876_);
v___x_3878_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3878_, 0, v___x_3736_);
lean_ctor_set(v___x_3878_, 1, v___x_3877_);
v_msg_3819_ = v___x_3878_;
v___y_3820_ = v_a_3690_;
v___y_3821_ = v_a_3691_;
v___y_3822_ = v_a_3692_;
v___y_3823_ = v_a_3693_;
goto v___jp_3818_;
}
else
{
lean_dec(v_val_3745_);
lean_dec(v_val_3742_);
v_msg_3819_ = v___x_3736_;
v___y_3820_ = v_a_3690_;
v___y_3821_ = v_a_3691_;
v___y_3822_ = v_a_3692_;
v___y_3823_ = v_a_3693_;
goto v___jp_3818_;
}
v___jp_3748_:
{
uint8_t v___x_3754_; 
v___x_3754_ = lean_unbox(v_a_3747_);
lean_dec(v_a_3747_);
if (v___x_3754_ == 0)
{
lean_dec(v_val_3731_);
lean_dec(v_hint_3689_);
v_extraMsg_3704_ = v_msg_3749_;
v___y_3705_ = v___y_3750_;
v___y_3706_ = v___y_3751_;
v___y_3707_ = v___y_3752_;
v___y_3708_ = v___y_3753_;
goto v___jp_3703_;
}
else
{
switch(lean_obj_tag(v_hint_3689_))
{
case 0:
{
lean_dec(v_val_3731_);
v_extraMsg_3704_ = v_msg_3749_;
v___y_3705_ = v___y_3750_;
v___y_3706_ = v___y_3751_;
v___y_3707_ = v___y_3752_;
v___y_3708_ = v___y_3753_;
goto v___jp_3703_;
}
case 1:
{
lean_object* v___x_3755_; 
lean_inc(v_declName_3688_);
v___x_3755_ = l_Lean_Linter_mkIdentHint(v_declName_3688_, v_val_3731_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_);
if (lean_obj_tag(v___x_3755_) == 0)
{
lean_object* v_a_3756_; lean_object* v___x_3757_; 
v_a_3756_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_a_3756_);
lean_dec_ref_known(v___x_3755_, 1);
v___x_3757_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3757_, 0, v_msg_3749_);
lean_ctor_set(v___x_3757_, 1, v_a_3756_);
v_extraMsg_3704_ = v___x_3757_;
v___y_3705_ = v___y_3750_;
v___y_3706_ = v___y_3751_;
v___y_3707_ = v___y_3752_;
v___y_3708_ = v___y_3753_;
goto v___jp_3703_;
}
else
{
lean_object* v_a_3758_; lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3765_; 
lean_dec_ref(v_msg_3749_);
lean_dec(v_declName_3688_);
v_a_3758_ = lean_ctor_get(v___x_3755_, 0);
v_isSharedCheck_3765_ = !lean_is_exclusive(v___x_3755_);
if (v_isSharedCheck_3765_ == 0)
{
v___x_3760_ = v___x_3755_;
v_isShared_3761_ = v_isSharedCheck_3765_;
goto v_resetjp_3759_;
}
else
{
lean_inc(v_a_3758_);
lean_dec(v___x_3755_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3765_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
lean_object* v___x_3763_; 
if (v_isShared_3761_ == 0)
{
v___x_3763_ = v___x_3760_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3764_; 
v_reuseFailAlloc_3764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3764_, 0, v_a_3758_);
v___x_3763_ = v_reuseFailAlloc_3764_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
return v___x_3763_;
}
}
}
}
default: 
{
lean_object* v_mk_3766_; lean_object* v___x_3767_; 
v_mk_3766_ = lean_ctor_get(v_hint_3689_, 0);
lean_inc_ref(v_mk_3766_);
lean_dec_ref_known(v_hint_3689_, 1);
lean_inc(v___y_3753_);
lean_inc_ref(v___y_3752_);
lean_inc(v___y_3751_);
lean_inc_ref(v___y_3750_);
v___x_3767_ = lean_apply_6(v_mk_3766_, v_val_3731_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_, lean_box(0));
if (lean_obj_tag(v___x_3767_) == 0)
{
lean_object* v_a_3768_; lean_object* v___x_3769_; 
v_a_3768_ = lean_ctor_get(v___x_3767_, 0);
lean_inc(v_a_3768_);
lean_dec_ref_known(v___x_3767_, 1);
v___x_3769_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3769_, 0, v_msg_3749_);
lean_ctor_set(v___x_3769_, 1, v_a_3768_);
v_extraMsg_3704_ = v___x_3769_;
v___y_3705_ = v___y_3750_;
v___y_3706_ = v___y_3751_;
v___y_3707_ = v___y_3752_;
v___y_3708_ = v___y_3753_;
goto v___jp_3703_;
}
else
{
lean_object* v_a_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3777_; 
lean_dec_ref(v_msg_3749_);
lean_dec(v_declName_3688_);
v_a_3770_ = lean_ctor_get(v___x_3767_, 0);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___x_3767_);
if (v_isSharedCheck_3777_ == 0)
{
v___x_3772_ = v___x_3767_;
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_a_3770_);
lean_dec(v___x_3767_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3775_; 
if (v_isShared_3773_ == 0)
{
v___x_3775_ = v___x_3772_;
goto v_reusejp_3774_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_a_3770_);
v___x_3775_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3774_;
}
v_reusejp_3774_:
{
return v___x_3775_;
}
}
}
}
}
}
}
v___jp_3778_:
{
lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; 
v___x_3785_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3786_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3786_, 0, v___x_3785_);
lean_ctor_set(v___x_3786_, 1, v___x_3733_);
v___x_3787_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__5, &l_Lean_Linter_checkDeprecated___closed__5_once, _init_l_Lean_Linter_checkDeprecated___closed__5);
v___x_3788_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3786_);
lean_ctor_set(v___x_3788_, 1, v___x_3787_);
v___x_3789_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3788_);
lean_ctor_set(v___x_3789_, 1, v___y_3784_);
v___x_3790_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__7, &l_Lean_Linter_checkDeprecated___closed__7_once, _init_l_Lean_Linter_checkDeprecated___closed__7);
v___x_3791_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3789_);
lean_ctor_set(v___x_3791_, 1, v___x_3790_);
v___x_3792_ = l_Lean_MessageData_ofName(v___x_3743_);
v___x_3793_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3791_);
lean_ctor_set(v___x_3793_, 1, v___x_3792_);
v___x_3794_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__9, &l_Lean_Linter_checkDeprecated___closed__9_once, _init_l_Lean_Linter_checkDeprecated___closed__9);
v___x_3795_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3795_, 0, v___x_3793_);
lean_ctor_set(v___x_3795_, 1, v___x_3794_);
v___x_3796_ = l_Lean_MessageData_note(v___x_3795_);
v___x_3797_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3797_, 0, v___y_3780_);
lean_ctor_set(v___x_3797_, 1, v___x_3796_);
v_msg_3749_ = v___x_3797_;
v___y_3750_ = v___y_3779_;
v___y_3751_ = v___y_3781_;
v___y_3752_ = v___y_3782_;
v___y_3753_ = v___y_3783_;
goto v___jp_3748_;
}
v___jp_3798_:
{
lean_object* v___x_3804_; 
v___x_3804_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__11, &l_Lean_Linter_checkDeprecated___closed__11_once, _init_l_Lean_Linter_checkDeprecated___closed__11);
v___y_3779_ = v___y_3800_;
v___y_3780_ = v___y_3799_;
v___y_3781_ = v___y_3801_;
v___y_3782_ = v___y_3802_;
v___y_3783_ = v___y_3803_;
v___y_3784_ = v___x_3804_;
goto v___jp_3778_;
}
v___jp_3805_:
{
lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; 
v___x_3812_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__13, &l_Lean_Linter_checkDeprecated___closed__13_once, _init_l_Lean_Linter_checkDeprecated___closed__13);
v___x_3813_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
lean_ctor_set(v___x_3813_, 1, v___y_3811_);
v___x_3814_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__15, &l_Lean_Linter_checkDeprecated___closed__15_once, _init_l_Lean_Linter_checkDeprecated___closed__15);
v___x_3815_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3813_);
lean_ctor_set(v___x_3815_, 1, v___x_3814_);
v___x_3816_ = l_Lean_MessageData_note(v___x_3815_);
v___x_3817_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3817_, 0, v___y_3807_);
lean_ctor_set(v___x_3817_, 1, v___x_3816_);
v_msg_3749_ = v___x_3817_;
v___y_3750_ = v___y_3806_;
v___y_3751_ = v___y_3808_;
v___y_3752_ = v___y_3809_;
v___y_3753_ = v___y_3810_;
goto v___jp_3748_;
}
v___jp_3818_:
{
uint8_t v___x_3824_; 
v___x_3824_ = l_Lean_Name_isAnonymous(v___x_3739_);
if (v___x_3824_ == 0)
{
uint8_t v___x_3825_; 
v___x_3825_ = lean_name_eq(v___x_3739_, v___x_3743_);
lean_dec(v___x_3739_);
if (v___x_3825_ == 0)
{
lean_dec(v___x_3743_);
lean_dec_ref(v_env_3738_);
lean_dec_ref(v___x_3733_);
if (lean_obj_tag(v_declName_3688_) == 1)
{
lean_object* v_str_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; 
v_str_3826_ = lean_ctor_get(v_declName_3688_, 1);
v___x_3827_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__17, &l_Lean_Linter_checkDeprecated___closed__17_once, _init_l_Lean_Linter_checkDeprecated___closed__17);
lean_inc_ref(v_str_3826_);
v___x_3828_ = l_Lean_stringToMessageData(v_str_3826_);
v___x_3829_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3829_, 0, v___x_3827_);
lean_ctor_set(v___x_3829_, 1, v___x_3828_);
v___x_3830_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__19, &l_Lean_Linter_checkDeprecated___closed__19_once, _init_l_Lean_Linter_checkDeprecated___closed__19);
v___x_3831_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3831_, 0, v___x_3829_);
lean_ctor_set(v___x_3831_, 1, v___x_3830_);
lean_inc(v_val_3731_);
v___x_3832_ = l_Lean_MessageData_ofConstName(v_val_3731_, v___x_3824_);
v___x_3833_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3833_, 0, v___x_3831_);
lean_ctor_set(v___x_3833_, 1, v___x_3832_);
v___x_3834_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__21, &l_Lean_Linter_checkDeprecated___closed__21_once, _init_l_Lean_Linter_checkDeprecated___closed__21);
v___x_3835_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3833_);
lean_ctor_set(v___x_3835_, 1, v___x_3834_);
v___y_3806_ = v___y_3820_;
v___y_3807_ = v_msg_3819_;
v___y_3808_ = v___y_3821_;
v___y_3809_ = v___y_3822_;
v___y_3810_ = v___y_3823_;
v___y_3811_ = v___x_3835_;
goto v___jp_3805_;
}
else
{
lean_object* v___x_3836_; 
v___x_3836_ = l_Lean_MessageData_nil;
v___y_3806_ = v___y_3820_;
v___y_3807_ = v_msg_3819_;
v___y_3808_ = v___y_3821_;
v___y_3809_ = v___y_3822_;
v___y_3810_ = v___y_3823_;
v___y_3811_ = v___x_3836_;
goto v___jp_3805_;
}
}
else
{
uint8_t v___x_3837_; 
lean_inc(v_declName_3688_);
lean_inc_ref(v_env_3738_);
v___x_3837_ = l_Lean_isProtected(v_env_3738_, v_declName_3688_);
if (v___x_3837_ == 0)
{
uint8_t v___x_3838_; 
lean_inc(v_val_3731_);
v___x_3838_ = l_Lean_isProtected(v_env_3738_, v_val_3731_);
if (v___x_3838_ == 0)
{
lean_dec(v___x_3743_);
lean_dec_ref(v___x_3733_);
v_msg_3749_ = v_msg_3819_;
v___y_3750_ = v___y_3820_;
v___y_3751_ = v___y_3821_;
v___y_3752_ = v___y_3822_;
v___y_3753_ = v___y_3823_;
goto v___jp_3748_;
}
else
{
lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3839_ = l_Lean_Name_revIter(v___x_3743_);
v___x_3840_ = lean_unsigned_to_nat(3u);
v___x_3841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3841_, 0, v___x_3840_);
lean_ctor_set(v___x_3841_, 1, v___x_3839_);
v___x_3842_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__14___closed__0));
v___x_3843_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v___x_3841_, v___x_3842_);
v___x_3844_ = lean_array_to_list(v___x_3843_);
if (lean_obj_tag(v___x_3844_) == 1)
{
lean_object* v_tail_3845_; 
v_tail_3845_ = lean_ctor_get(v___x_3844_, 1);
lean_inc(v_tail_3845_);
if (lean_obj_tag(v_tail_3845_) == 1)
{
lean_object* v_tail_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3865_; 
v_tail_3846_ = lean_ctor_get(v_tail_3845_, 1);
v_isSharedCheck_3865_ = !lean_is_exclusive(v_tail_3845_);
if (v_isSharedCheck_3865_ == 0)
{
lean_object* v_unused_3866_; 
v_unused_3866_ = lean_ctor_get(v_tail_3845_, 0);
lean_dec(v_unused_3866_);
v___x_3848_ = v_tail_3845_;
v_isShared_3849_ = v_isSharedCheck_3865_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_tail_3846_);
lean_dec(v_tail_3845_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3865_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
if (lean_obj_tag(v_tail_3846_) == 0)
{
lean_object* v_head_3850_; lean_object* v___x_3852_; uint8_t v_isShared_3853_; uint8_t v_isSharedCheck_3863_; 
v_head_3850_ = lean_ctor_get(v___x_3844_, 0);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3844_);
if (v_isSharedCheck_3863_ == 0)
{
lean_object* v_unused_3864_; 
v_unused_3864_ = lean_ctor_get(v___x_3844_, 1);
lean_dec(v_unused_3864_);
v___x_3852_ = v___x_3844_;
v_isShared_3853_ = v_isSharedCheck_3863_;
goto v_resetjp_3851_;
}
else
{
lean_inc(v_head_3850_);
lean_dec(v___x_3844_);
v___x_3852_ = lean_box(0);
v_isShared_3853_ = v_isSharedCheck_3863_;
goto v_resetjp_3851_;
}
v_resetjp_3851_:
{
lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3857_; 
v___x_3854_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__23, &l_Lean_Linter_checkDeprecated___closed__23_once, _init_l_Lean_Linter_checkDeprecated___closed__23);
v___x_3855_ = l_Lean_MessageData_ofName(v_head_3850_);
if (v_isShared_3849_ == 0)
{
lean_ctor_set_tag(v___x_3848_, 7);
lean_ctor_set(v___x_3848_, 1, v___x_3855_);
lean_ctor_set(v___x_3848_, 0, v___x_3854_);
v___x_3857_ = v___x_3848_;
goto v_reusejp_3856_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v___x_3854_);
lean_ctor_set(v_reuseFailAlloc_3862_, 1, v___x_3855_);
v___x_3857_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3856_;
}
v_reusejp_3856_:
{
lean_object* v___x_3858_; lean_object* v___x_3860_; 
v___x_3858_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__25, &l_Lean_Linter_checkDeprecated___closed__25_once, _init_l_Lean_Linter_checkDeprecated___closed__25);
if (v_isShared_3853_ == 0)
{
lean_ctor_set_tag(v___x_3852_, 7);
lean_ctor_set(v___x_3852_, 1, v___x_3858_);
lean_ctor_set(v___x_3852_, 0, v___x_3857_);
v___x_3860_ = v___x_3852_;
goto v_reusejp_3859_;
}
else
{
lean_object* v_reuseFailAlloc_3861_; 
v_reuseFailAlloc_3861_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3861_, 0, v___x_3857_);
lean_ctor_set(v_reuseFailAlloc_3861_, 1, v___x_3858_);
v___x_3860_ = v_reuseFailAlloc_3861_;
goto v_reusejp_3859_;
}
v_reusejp_3859_:
{
v___y_3779_ = v___y_3820_;
v___y_3780_ = v_msg_3819_;
v___y_3781_ = v___y_3821_;
v___y_3782_ = v___y_3822_;
v___y_3783_ = v___y_3823_;
v___y_3784_ = v___x_3860_;
goto v___jp_3778_;
}
}
}
}
else
{
lean_del_object(v___x_3848_);
lean_dec(v_tail_3846_);
lean_dec_ref_known(v___x_3844_, 2);
v___y_3799_ = v_msg_3819_;
v___y_3800_ = v___y_3820_;
v___y_3801_ = v___y_3821_;
v___y_3802_ = v___y_3822_;
v___y_3803_ = v___y_3823_;
goto v___jp_3798_;
}
}
}
else
{
lean_dec(v_tail_3845_);
lean_dec_ref_known(v___x_3844_, 2);
v___y_3799_ = v_msg_3819_;
v___y_3800_ = v___y_3820_;
v___y_3801_ = v___y_3821_;
v___y_3802_ = v___y_3822_;
v___y_3803_ = v___y_3823_;
goto v___jp_3798_;
}
}
else
{
lean_dec(v___x_3844_);
v___y_3799_ = v_msg_3819_;
v___y_3800_ = v___y_3820_;
v___y_3801_ = v___y_3821_;
v___y_3802_ = v___y_3822_;
v___y_3803_ = v___y_3823_;
goto v___jp_3798_;
}
}
}
else
{
lean_dec(v___x_3743_);
lean_dec_ref(v_env_3738_);
lean_dec_ref(v___x_3733_);
v_msg_3749_ = v_msg_3819_;
v___y_3750_ = v___y_3820_;
v___y_3751_ = v___y_3821_;
v___y_3752_ = v___y_3822_;
v___y_3753_ = v___y_3823_;
goto v___jp_3748_;
}
}
}
else
{
lean_dec(v___x_3743_);
lean_dec(v___x_3739_);
lean_dec_ref(v_env_3738_);
lean_dec_ref(v___x_3733_);
v_msg_3749_ = v_msg_3819_;
v___y_3750_ = v___y_3820_;
v___y_3751_ = v___y_3821_;
v___y_3752_ = v___y_3822_;
v___y_3753_ = v___y_3823_;
goto v___jp_3748_;
}
}
}
else
{
lean_object* v_a_3879_; lean_object* v___x_3881_; uint8_t v_isShared_3882_; uint8_t v_isSharedCheck_3886_; 
lean_dec(v_val_3745_);
lean_dec(v___x_3743_);
lean_dec(v_val_3742_);
lean_dec(v___x_3739_);
lean_dec_ref(v_env_3738_);
lean_dec_ref_known(v___x_3736_, 2);
lean_dec_ref(v___x_3733_);
lean_dec(v_val_3731_);
lean_dec(v_hint_3689_);
lean_dec(v_declName_3688_);
v_a_3879_ = lean_ctor_get(v___x_3746_, 0);
v_isSharedCheck_3886_ = !lean_is_exclusive(v___x_3746_);
if (v_isSharedCheck_3886_ == 0)
{
v___x_3881_ = v___x_3746_;
v_isShared_3882_ = v_isSharedCheck_3886_;
goto v_resetjp_3880_;
}
else
{
lean_inc(v_a_3879_);
lean_dec(v___x_3746_);
v___x_3881_ = lean_box(0);
v_isShared_3882_ = v_isSharedCheck_3886_;
goto v_resetjp_3880_;
}
v_resetjp_3880_:
{
lean_object* v___x_3884_; 
if (v_isShared_3882_ == 0)
{
v___x_3884_ = v___x_3881_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v_a_3879_);
v___x_3884_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
return v___x_3884_;
}
}
}
}
else
{
lean_dec(v___x_3744_);
lean_dec(v___x_3743_);
lean_dec(v_val_3742_);
lean_dec(v___x_3739_);
lean_dec_ref(v_env_3738_);
lean_dec_ref(v___x_3733_);
lean_dec(v_val_3731_);
lean_dec(v_hint_3689_);
v_extraMsg_3704_ = v___x_3736_;
v___y_3705_ = v_a_3690_;
v___y_3706_ = v_a_3691_;
v___y_3707_ = v_a_3692_;
v___y_3708_ = v_a_3693_;
goto v___jp_3703_;
}
}
else
{
lean_dec(v___x_3741_);
lean_dec(v___x_3739_);
lean_dec_ref(v_env_3738_);
lean_dec_ref(v___x_3733_);
lean_dec(v_val_3731_);
lean_dec(v_hint_3689_);
v_extraMsg_3704_ = v___x_3736_;
v___y_3705_ = v_a_3690_;
v___y_3706_ = v_a_3691_;
v___y_3707_ = v_a_3692_;
v___y_3708_ = v_a_3693_;
goto v___jp_3703_;
}
}
}
else
{
lean_object* v_val_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
lean_inc_ref(v_text_x3f_3728_);
lean_dec(v_val_3727_);
lean_dec(v_hint_3689_);
v_val_3887_ = lean_ctor_get(v_text_x3f_3728_, 0);
lean_inc(v_val_3887_);
lean_dec_ref_known(v_text_x3f_3728_, 1);
v___x_3888_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__27, &l_Lean_Linter_checkDeprecated___closed__27_once, _init_l_Lean_Linter_checkDeprecated___closed__27);
v___x_3889_ = l_Lean_stringToMessageData(v_val_3887_);
v___x_3890_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3888_);
lean_ctor_set(v___x_3890_, 1, v___x_3889_);
v_extraMsg_3704_ = v___x_3890_;
v___y_3705_ = v_a_3690_;
v___y_3706_ = v_a_3691_;
v___y_3707_ = v_a_3692_;
v___y_3708_ = v_a_3693_;
goto v___jp_3703_;
}
}
else
{
lean_object* v___x_3891_; lean_object* v___x_3893_; 
lean_dec(v___x_3726_);
lean_dec(v_hint_3689_);
lean_dec(v_declName_3688_);
v___x_3891_ = lean_box(0);
if (v_isShared_3700_ == 0)
{
lean_ctor_set(v___x_3699_, 0, v___x_3891_);
v___x_3893_ = v___x_3699_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3894_; 
v_reuseFailAlloc_3894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3894_, 0, v___x_3891_);
v___x_3893_ = v_reuseFailAlloc_3894_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
return v___x_3893_;
}
}
}
v___jp_3703_:
{
lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; 
v___x_3709_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3710_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3711_ = l_Lean_MessageData_ofConstName(v_declName_3688_, v___x_3702_);
v___x_3712_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3712_, 0, v___x_3710_);
lean_ctor_set(v___x_3712_, 1, v___x_3711_);
v___x_3713_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__1, &l_Lean_Linter_checkDeprecated___closed__1_once, _init_l_Lean_Linter_checkDeprecated___closed__1);
v___x_3714_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3714_, 0, v___x_3712_);
lean_ctor_set(v___x_3714_, 1, v___x_3713_);
v___x_3715_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3714_);
lean_ctor_set(v___x_3715_, 1, v_extraMsg_3704_);
v___x_3716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3716_, 0, v___x_3709_);
lean_ctor_set(v___x_3716_, 1, v___x_3715_);
v___x_3717_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40(v___x_3716_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_);
return v___x_3717_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object* v_declName_3896_, lean_object* v_hint_3897_, lean_object* v_a_3898_, lean_object* v_a_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_){
_start:
{
lean_object* v_res_3903_; 
v_res_3903_ = l_Lean_Linter_checkDeprecated(v_declName_3896_, v_hint_3897_, v_a_3898_, v_a_3899_, v_a_3900_, v_a_3901_);
lean_dec(v_a_3901_);
lean_dec_ref(v_a_3900_);
lean_dec(v_a_3899_);
lean_dec_ref(v_a_3898_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object* v_o_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_){
_start:
{
lean_object* v___x_3910_; 
v___x_3910_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3904_, v___y_3908_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object* v_o_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_){
_start:
{
lean_object* v_res_3917_; 
v_res_3917_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(v_o_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_);
lean_dec(v___y_3915_);
lean_dec_ref(v___y_3914_);
lean_dec(v___y_3913_);
lean_dec_ref(v___y_3912_);
return v_res_3917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object* v_inst_3918_, lean_object* v_R_3919_, lean_object* v_a_3920_, lean_object* v_b_3921_){
_start:
{
lean_object* v___x_3922_; 
v___x_3922_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v_a_3920_, v_b_3921_);
return v___x_3922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt(lean_object* v_ref_3923_, lean_object* v_declName_3924_, lean_object* v_hint_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_){
_start:
{
lean_object* v_toCold_3931_; lean_object* v_currRecDepth_3932_; lean_object* v_ref_3933_; uint16_t v_optionFlags_3934_; uint8_t v_suppressElabErrors_3935_; uint8_t v_checkDeprecated_3936_; uint8_t v_isRecordingDeps_3937_; lean_object* v_ref_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; 
v_toCold_3931_ = lean_ctor_get(v_a_3928_, 0);
v_currRecDepth_3932_ = lean_ctor_get(v_a_3928_, 1);
v_ref_3933_ = lean_ctor_get(v_a_3928_, 2);
v_optionFlags_3934_ = lean_ctor_get_uint16(v_a_3928_, sizeof(void*)*3);
v_suppressElabErrors_3935_ = lean_ctor_get_uint8(v_a_3928_, sizeof(void*)*3 + 2);
v_checkDeprecated_3936_ = lean_ctor_get_uint8(v_a_3928_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3937_ = lean_ctor_get_uint8(v_a_3928_, sizeof(void*)*3 + 4);
v_ref_3938_ = l_Lean_replaceRef(v_ref_3923_, v_ref_3933_);
lean_inc(v_currRecDepth_3932_);
lean_inc_ref(v_toCold_3931_);
v___x_3939_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3939_, 0, v_toCold_3931_);
lean_ctor_set(v___x_3939_, 1, v_currRecDepth_3932_);
lean_ctor_set(v___x_3939_, 2, v_ref_3938_);
lean_ctor_set_uint16(v___x_3939_, sizeof(void*)*3, v_optionFlags_3934_);
lean_ctor_set_uint8(v___x_3939_, sizeof(void*)*3 + 2, v_suppressElabErrors_3935_);
lean_ctor_set_uint8(v___x_3939_, sizeof(void*)*3 + 3, v_checkDeprecated_3936_);
lean_ctor_set_uint8(v___x_3939_, sizeof(void*)*3 + 4, v_isRecordingDeps_3937_);
v___x_3940_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_ref_3923_, v___x_3939_);
if (lean_obj_tag(v___x_3940_) == 0)
{
lean_object* v_a_3941_; lean_object* v___x_3943_; uint8_t v_isShared_3944_; uint8_t v_isSharedCheck_3951_; 
v_a_3941_ = lean_ctor_get(v___x_3940_, 0);
v_isSharedCheck_3951_ = !lean_is_exclusive(v___x_3940_);
if (v_isSharedCheck_3951_ == 0)
{
v___x_3943_ = v___x_3940_;
v_isShared_3944_ = v_isSharedCheck_3951_;
goto v_resetjp_3942_;
}
else
{
lean_inc(v_a_3941_);
lean_dec(v___x_3940_);
v___x_3943_ = lean_box(0);
v_isShared_3944_ = v_isSharedCheck_3951_;
goto v_resetjp_3942_;
}
v_resetjp_3942_:
{
uint8_t v___x_3945_; 
v___x_3945_ = lean_unbox(v_a_3941_);
lean_dec(v_a_3941_);
if (v___x_3945_ == 0)
{
lean_object* v___x_3946_; lean_object* v___x_3948_; 
lean_dec_ref_known(v___x_3939_, 3);
lean_dec(v_hint_3925_);
lean_dec(v_declName_3924_);
v___x_3946_ = lean_box(0);
if (v_isShared_3944_ == 0)
{
lean_ctor_set(v___x_3943_, 0, v___x_3946_);
v___x_3948_ = v___x_3943_;
goto v_reusejp_3947_;
}
else
{
lean_object* v_reuseFailAlloc_3949_; 
v_reuseFailAlloc_3949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3949_, 0, v___x_3946_);
v___x_3948_ = v_reuseFailAlloc_3949_;
goto v_reusejp_3947_;
}
v_reusejp_3947_:
{
return v___x_3948_;
}
}
else
{
lean_object* v___x_3950_; 
lean_del_object(v___x_3943_);
v___x_3950_ = l_Lean_Linter_checkDeprecated(v_declName_3924_, v_hint_3925_, v_a_3926_, v_a_3927_, v___x_3939_, v_a_3929_);
lean_dec_ref_known(v___x_3939_, 3);
return v___x_3950_;
}
}
}
else
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3959_; 
lean_dec_ref_known(v___x_3939_, 3);
lean_dec(v_hint_3925_);
lean_dec(v_declName_3924_);
v_a_3952_ = lean_ctor_get(v___x_3940_, 0);
v_isSharedCheck_3959_ = !lean_is_exclusive(v___x_3940_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3954_ = v___x_3940_;
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v___x_3940_);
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
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object* v_ref_3960_, lean_object* v_declName_3961_, lean_object* v_hint_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_, lean_object* v_a_3965_, lean_object* v_a_3966_, lean_object* v_a_3967_){
_start:
{
lean_object* v_res_3968_; 
v_res_3968_ = l_Lean_Linter_checkDeprecatedAt(v_ref_3960_, v_declName_3961_, v_hint_3962_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_);
lean_dec(v_a_3966_);
lean_dec_ref(v_a_3965_);
lean_dec(v_a_3964_);
lean_dec_ref(v_a_3963_);
lean_dec(v_ref_3960_);
return v_res_3968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t v_sz_3969_, size_t v_i_3970_, lean_object* v_bs_3971_){
_start:
{
uint8_t v___x_3972_; 
v___x_3972_ = lean_usize_dec_lt(v_i_3970_, v_sz_3969_);
if (v___x_3972_ == 0)
{
lean_object* v___x_3973_; 
v___x_3973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3973_, 0, v_bs_3971_);
return v___x_3973_;
}
else
{
lean_object* v_v_3974_; lean_object* v___x_3975_; 
v_v_3974_ = lean_array_uget_borrowed(v_bs_3971_, v_i_3970_);
v___x_3975_ = l_Lean_Syntax_getRange_x3f(v_v_3974_, v___x_3972_);
if (lean_obj_tag(v___x_3975_) == 0)
{
lean_object* v___x_3976_; 
lean_dec_ref(v_bs_3971_);
v___x_3976_ = lean_box(0);
return v___x_3976_;
}
else
{
lean_object* v_val_3977_; lean_object* v___x_3978_; lean_object* v_bs_x27_3979_; size_t v___x_3980_; size_t v___x_3981_; lean_object* v___x_3982_; 
v_val_3977_ = lean_ctor_get(v___x_3975_, 0);
lean_inc(v_val_3977_);
lean_dec_ref_known(v___x_3975_, 1);
v___x_3978_ = lean_unsigned_to_nat(0u);
v_bs_x27_3979_ = lean_array_uset(v_bs_3971_, v_i_3970_, v___x_3978_);
v___x_3980_ = ((size_t)1ULL);
v___x_3981_ = lean_usize_add(v_i_3970_, v___x_3980_);
v___x_3982_ = lean_array_uset(v_bs_x27_3979_, v_i_3970_, v_val_3977_);
v_i_3970_ = v___x_3981_;
v_bs_3971_ = v___x_3982_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object* v_sz_3984_, lean_object* v_i_3985_, lean_object* v_bs_3986_){
_start:
{
size_t v_sz_boxed_3987_; size_t v_i_boxed_3988_; lean_object* v_res_3989_; 
v_sz_boxed_3987_ = lean_unbox_usize(v_sz_3984_);
lean_dec(v_sz_3984_);
v_i_boxed_3988_ = lean_unbox_usize(v_i_3985_);
lean_dec(v_i_3985_);
v_res_3989_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_boxed_3987_, v_i_boxed_3988_, v_bs_3986_);
return v_res_3989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object* v_whole_3995_, lean_object* v_elems_3996_, lean_object* v_i_3997_, lean_object* v_a_3998_){
_start:
{
lean_object* v_toCold_4003_; lean_object* v_fileMap_4004_; lean_object* v_source_4005_; uint8_t v___x_4006_; lean_object* v___x_4007_; 
v_toCold_4003_ = lean_ctor_get(v_a_3998_, 0);
v_fileMap_4004_ = lean_ctor_get(v_toCold_4003_, 1);
v_source_4005_ = lean_ctor_get(v_fileMap_4004_, 0);
v___x_4006_ = 1;
v___x_4007_ = l_Lean_Syntax_getSubstring_x3f(v_whole_3995_, v___x_4006_, v___x_4006_);
if (lean_obj_tag(v___x_4007_) == 0)
{
lean_dec_ref(v_elems_3996_);
lean_dec(v_whole_3995_);
goto v___jp_4000_;
}
else
{
lean_object* v_val_4008_; lean_object* v___x_4010_; uint8_t v_isShared_4011_; uint8_t v_isSharedCheck_4078_; 
v_val_4008_ = lean_ctor_get(v___x_4007_, 0);
v_isSharedCheck_4078_ = !lean_is_exclusive(v___x_4007_);
if (v_isSharedCheck_4078_ == 0)
{
v___x_4010_ = v___x_4007_;
v_isShared_4011_ = v_isSharedCheck_4078_;
goto v_resetjp_4009_;
}
else
{
lean_inc(v_val_4008_);
lean_dec(v___x_4007_);
v___x_4010_ = lean_box(0);
v_isShared_4011_ = v_isSharedCheck_4078_;
goto v_resetjp_4009_;
}
v_resetjp_4009_:
{
lean_object* v_str_4012_; uint8_t v___x_4013_; 
v_str_4012_ = lean_ctor_get(v_val_4008_, 0);
lean_inc_ref(v_str_4012_);
lean_dec(v_val_4008_);
v___x_4013_ = lean_string_dec_eq(v_str_4012_, v_source_4005_);
lean_dec_ref(v_str_4012_);
if (v___x_4013_ == 0)
{
lean_del_object(v___x_4010_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_whole_3995_);
goto v___jp_4000_;
}
else
{
lean_object* v___x_4014_; 
v___x_4014_ = l_Lean_Syntax_getRange_x3f(v_whole_3995_, v___x_4006_);
if (lean_obj_tag(v___x_4014_) == 1)
{
lean_object* v_val_4015_; lean_object* v___x_4017_; uint8_t v_isShared_4018_; uint8_t v_isSharedCheck_4075_; 
v_val_4015_ = lean_ctor_get(v___x_4014_, 0);
v_isSharedCheck_4075_ = !lean_is_exclusive(v___x_4014_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_4017_ = v___x_4014_;
v_isShared_4018_ = v_isSharedCheck_4075_;
goto v_resetjp_4016_;
}
else
{
lean_inc(v_val_4015_);
lean_dec(v___x_4014_);
v___x_4017_ = lean_box(0);
v_isShared_4018_ = v_isSharedCheck_4075_;
goto v_resetjp_4016_;
}
v_resetjp_4016_:
{
lean_object* v_fst_4020_; lean_object* v_snd_4021_; size_t v_sz_4039_; size_t v___x_4040_; lean_object* v___x_4041_; 
v_sz_4039_ = lean_array_size(v_elems_3996_);
v___x_4040_ = ((size_t)0ULL);
v___x_4041_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_4039_, v___x_4040_, v_elems_3996_);
if (lean_obj_tag(v___x_4041_) == 1)
{
lean_object* v_val_4042_; lean_object* v___x_4044_; uint8_t v_isShared_4045_; uint8_t v_isSharedCheck_4072_; 
v_val_4042_ = lean_ctor_get(v___x_4041_, 0);
v_isSharedCheck_4072_ = !lean_is_exclusive(v___x_4041_);
if (v_isSharedCheck_4072_ == 0)
{
v___x_4044_ = v___x_4041_;
v_isShared_4045_ = v_isSharedCheck_4072_;
goto v_resetjp_4043_;
}
else
{
lean_inc(v_val_4042_);
lean_dec(v___x_4041_);
v___x_4044_ = lean_box(0);
v_isShared_4045_ = v_isSharedCheck_4072_;
goto v_resetjp_4043_;
}
v_resetjp_4043_:
{
lean_object* v___x_4046_; uint8_t v___x_4047_; 
v___x_4046_ = lean_array_get_size(v_val_4042_);
v___x_4047_ = lean_nat_dec_lt(v_i_3997_, v___x_4046_);
if (v___x_4047_ == 0)
{
lean_object* v___x_4048_; lean_object* v___x_4049_; 
lean_del_object(v___x_4044_);
lean_dec(v_val_4042_);
lean_del_object(v___x_4017_);
lean_dec(v_val_4015_);
lean_del_object(v___x_4010_);
lean_dec(v_whole_3995_);
v___x_4048_ = lean_box(0);
v___x_4049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4049_, 0, v___x_4048_);
return v___x_4049_;
}
else
{
lean_object* v___x_4050_; uint8_t v___x_4051_; 
v___x_4050_ = lean_unsigned_to_nat(1u);
v___x_4051_ = lean_nat_dec_eq(v___x_4046_, v___x_4050_);
if (v___x_4051_ == 0)
{
lean_object* v___x_4052_; lean_object* v___x_4053_; uint8_t v___x_4054_; 
lean_del_object(v___x_4044_);
v___x_4052_ = lean_array_fget_borrowed(v_val_4042_, v_i_3997_);
v___x_4053_ = lean_nat_add(v_i_3997_, v___x_4050_);
v___x_4054_ = lean_nat_dec_lt(v___x_4053_, v___x_4046_);
if (v___x_4054_ == 0)
{
lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v_stop_4058_; lean_object* v_stop_4059_; 
lean_inc(v___x_4052_);
lean_dec(v___x_4053_);
v___x_4055_ = l_Lean_Syntax_instInhabitedRange_default;
v___x_4056_ = lean_nat_sub(v_i_3997_, v___x_4050_);
v___x_4057_ = lean_array_get(v___x_4055_, v_val_4042_, v___x_4056_);
lean_dec(v___x_4056_);
lean_dec(v_val_4042_);
v_stop_4058_ = lean_ctor_get(v___x_4057_, 1);
lean_inc(v_stop_4058_);
lean_dec(v___x_4057_);
v_stop_4059_ = lean_ctor_get(v___x_4052_, 1);
lean_inc(v_stop_4059_);
lean_dec(v___x_4052_);
v_fst_4020_ = v_stop_4058_;
v_snd_4021_ = v_stop_4059_;
goto v___jp_4019_;
}
else
{
lean_object* v_start_4060_; lean_object* v___x_4061_; lean_object* v_start_4062_; 
v_start_4060_ = lean_ctor_get(v___x_4052_, 0);
lean_inc(v_start_4060_);
v___x_4061_ = lean_array_fget(v_val_4042_, v___x_4053_);
lean_dec(v___x_4053_);
lean_dec(v_val_4042_);
v_start_4062_ = lean_ctor_get(v___x_4061_, 0);
lean_inc(v_start_4062_);
lean_dec(v___x_4061_);
v_fst_4020_ = v_start_4060_;
v_snd_4021_ = v_start_4062_;
goto v___jp_4019_;
}
}
else
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4066_; 
lean_dec(v_val_4042_);
lean_del_object(v___x_4017_);
lean_dec(v_val_4015_);
lean_del_object(v___x_4010_);
v___x_4063_ = lean_box(0);
v___x_4064_ = ((lean_object*)(l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1));
if (v_isShared_4045_ == 0)
{
lean_ctor_set(v___x_4044_, 0, v_whole_3995_);
v___x_4066_ = v___x_4044_;
goto v_reusejp_4065_;
}
else
{
lean_object* v_reuseFailAlloc_4071_; 
v_reuseFailAlloc_4071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4071_, 0, v_whole_3995_);
v___x_4066_ = v_reuseFailAlloc_4071_;
goto v_reusejp_4065_;
}
v_reusejp_4065_:
{
uint8_t v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4067_ = 0;
v___x_4068_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4068_, 0, v___x_4064_);
lean_ctor_set(v___x_4068_, 1, v___x_4066_);
lean_ctor_set(v___x_4068_, 2, v___x_4063_);
lean_ctor_set_uint8(v___x_4068_, sizeof(void*)*3, v___x_4067_);
v___x_4069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4069_, 0, v___x_4068_);
v___x_4070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4070_, 0, v___x_4069_);
return v___x_4070_;
}
}
}
}
}
else
{
lean_object* v___x_4073_; lean_object* v___x_4074_; 
lean_dec(v___x_4041_);
lean_del_object(v___x_4017_);
lean_dec(v_val_4015_);
lean_del_object(v___x_4010_);
lean_dec(v_whole_3995_);
v___x_4073_ = lean_box(0);
v___x_4074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4074_, 0, v___x_4073_);
return v___x_4074_;
}
v___jp_4019_:
{
lean_object* v_start_4022_; lean_object* v_stop_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4031_; 
v_start_4022_ = lean_ctor_get(v_val_4015_, 0);
lean_inc(v_start_4022_);
v_stop_4023_ = lean_ctor_get(v_val_4015_, 1);
lean_inc(v_stop_4023_);
lean_dec(v_val_4015_);
v___x_4024_ = lean_string_utf8_extract(v_source_4005_, v_start_4022_, v_fst_4020_);
lean_dec(v_fst_4020_);
lean_dec(v_start_4022_);
v___x_4025_ = lean_string_utf8_extract(v_source_4005_, v_snd_4021_, v_stop_4023_);
lean_dec(v_stop_4023_);
lean_dec(v_snd_4021_);
v___x_4026_ = lean_string_append(v___x_4024_, v___x_4025_);
lean_dec_ref(v___x_4025_);
v___x_4027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4027_, 0, v___x_4026_);
v___x_4028_ = lean_box(0);
v___x_4029_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4029_, 0, v___x_4027_);
lean_ctor_set(v___x_4029_, 1, v___x_4028_);
lean_ctor_set(v___x_4029_, 2, v___x_4028_);
lean_ctor_set(v___x_4029_, 3, v___x_4028_);
lean_ctor_set(v___x_4029_, 4, v___x_4028_);
lean_ctor_set(v___x_4029_, 5, v___x_4028_);
if (v_isShared_4018_ == 0)
{
lean_ctor_set(v___x_4017_, 0, v_whole_3995_);
v___x_4031_ = v___x_4017_;
goto v_reusejp_4030_;
}
else
{
lean_object* v_reuseFailAlloc_4038_; 
v_reuseFailAlloc_4038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4038_, 0, v_whole_3995_);
v___x_4031_ = v_reuseFailAlloc_4038_;
goto v_reusejp_4030_;
}
v_reusejp_4030_:
{
uint8_t v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4035_; 
v___x_4032_ = 0;
v___x_4033_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4033_, 0, v___x_4029_);
lean_ctor_set(v___x_4033_, 1, v___x_4031_);
lean_ctor_set(v___x_4033_, 2, v___x_4028_);
lean_ctor_set_uint8(v___x_4033_, sizeof(void*)*3, v___x_4032_);
if (v_isShared_4011_ == 0)
{
lean_ctor_set(v___x_4010_, 0, v___x_4033_);
v___x_4035_ = v___x_4010_;
goto v_reusejp_4034_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v___x_4033_);
v___x_4035_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4034_;
}
v_reusejp_4034_:
{
lean_object* v___x_4036_; 
v___x_4036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4036_, 0, v___x_4035_);
return v___x_4036_;
}
}
}
}
}
else
{
lean_object* v___x_4076_; lean_object* v___x_4077_; 
lean_dec(v___x_4014_);
lean_del_object(v___x_4010_);
lean_dec_ref(v_elems_3996_);
lean_dec(v_whole_3995_);
v___x_4076_ = lean_box(0);
v___x_4077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4077_, 0, v___x_4076_);
return v___x_4077_;
}
}
}
}
v___jp_4000_:
{
lean_object* v___x_4001_; lean_object* v___x_4002_; 
v___x_4001_ = lean_box(0);
v___x_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4001_);
return v___x_4002_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object* v_whole_4079_, lean_object* v_elems_4080_, lean_object* v_i_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_){
_start:
{
lean_object* v_res_4084_; 
v_res_4084_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4079_, v_elems_4080_, v_i_4081_, v_a_4082_);
lean_dec_ref(v_a_4082_);
lean_dec(v_i_4081_);
return v_res_4084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion(lean_object* v_whole_4085_, lean_object* v_elems_4086_, lean_object* v_i_4087_, lean_object* v_a_4088_, lean_object* v_a_4089_){
_start:
{
lean_object* v___x_4091_; 
v___x_4091_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4085_, v_elems_4086_, v_i_4087_, v_a_4088_);
return v___x_4091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___boxed(lean_object* v_whole_4092_, lean_object* v_elems_4093_, lean_object* v_i_4094_, lean_object* v_a_4095_, lean_object* v_a_4096_, lean_object* v_a_4097_){
_start:
{
lean_object* v_res_4098_; 
v_res_4098_ = l_Lean_Linter_mkListRemovalSuggestion(v_whole_4092_, v_elems_4093_, v_i_4094_, v_a_4095_, v_a_4096_);
lean_dec(v_a_4096_);
lean_dec_ref(v_a_4095_);
lean_dec(v_i_4094_);
return v_res_4098_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(lean_object* v_declName_4099_, lean_object* v_as_4100_, size_t v_i_4101_, size_t v_stop_4102_){
_start:
{
uint8_t v___x_4103_; 
v___x_4103_ = lean_usize_dec_eq(v_i_4101_, v_stop_4102_);
if (v___x_4103_ == 0)
{
lean_object* v___x_4104_; lean_object* v_projFn_4105_; uint8_t v___x_4106_; 
v___x_4104_ = lean_array_uget_borrowed(v_as_4100_, v_i_4101_);
v_projFn_4105_ = lean_ctor_get(v___x_4104_, 1);
v___x_4106_ = lean_name_eq(v_projFn_4105_, v_declName_4099_);
if (v___x_4106_ == 0)
{
size_t v___x_4107_; size_t v___x_4108_; 
v___x_4107_ = ((size_t)1ULL);
v___x_4108_ = lean_usize_add(v_i_4101_, v___x_4107_);
v_i_4101_ = v___x_4108_;
goto _start;
}
else
{
return v___x_4106_;
}
}
else
{
uint8_t v___x_4110_; 
v___x_4110_ = 0;
return v___x_4110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0___boxed(lean_object* v_declName_4111_, lean_object* v_as_4112_, lean_object* v_i_4113_, lean_object* v_stop_4114_){
_start:
{
size_t v_i_boxed_4115_; size_t v_stop_boxed_4116_; uint8_t v_res_4117_; lean_object* v_r_4118_; 
v_i_boxed_4115_ = lean_unbox_usize(v_i_4113_);
lean_dec(v_i_4113_);
v_stop_boxed_4116_ = lean_unbox_usize(v_stop_4114_);
lean_dec(v_stop_4114_);
v_res_4117_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4111_, v_as_4112_, v_i_boxed_4115_, v_stop_boxed_4116_);
lean_dec_ref(v_as_4112_);
lean_dec(v_declName_4111_);
v_r_4118_ = lean_box(v_res_4117_);
return v_r_4118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(lean_object* v_env_4119_, lean_object* v_declName_4120_){
_start:
{
lean_object* v___y_4144_; lean_object* v___x_4161_; 
lean_inc(v_declName_4120_);
lean_inc_ref(v_env_4119_);
v___x_4161_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_4119_, v_declName_4120_);
if (lean_obj_tag(v___x_4161_) == 0)
{
lean_inc(v_declName_4120_);
v___y_4144_ = v_declName_4120_;
goto v___jp_4143_;
}
else
{
lean_object* v_val_4162_; lean_object* v_ctorName_4163_; 
v_val_4162_ = lean_ctor_get(v___x_4161_, 0);
lean_inc(v_val_4162_);
lean_dec_ref_known(v___x_4161_, 1);
v_ctorName_4163_ = lean_ctor_get(v_val_4162_, 0);
lean_inc(v_ctorName_4163_);
lean_dec(v_val_4162_);
v___y_4144_ = v_ctorName_4163_;
goto v___jp_4143_;
}
v___jp_4121_:
{
lean_object* v_structName_4122_; lean_object* v___x_4123_; 
v_structName_4122_ = l_Lean_Name_getPrefix(v_declName_4120_);
lean_inc(v_structName_4122_);
v___x_4123_ = l_Lean_getStructureInfo_x3f(v_env_4119_, v_structName_4122_);
if (lean_obj_tag(v___x_4123_) == 0)
{
lean_object* v___x_4124_; 
lean_dec(v_structName_4122_);
lean_dec(v_declName_4120_);
v___x_4124_ = lean_box(0);
return v___x_4124_;
}
else
{
lean_object* v_val_4125_; lean_object* v___x_4127_; uint8_t v_isShared_4128_; uint8_t v_isSharedCheck_4142_; 
v_val_4125_ = lean_ctor_get(v___x_4123_, 0);
v_isSharedCheck_4142_ = !lean_is_exclusive(v___x_4123_);
if (v_isSharedCheck_4142_ == 0)
{
v___x_4127_ = v___x_4123_;
v_isShared_4128_ = v_isSharedCheck_4142_;
goto v_resetjp_4126_;
}
else
{
lean_inc(v_val_4125_);
lean_dec(v___x_4123_);
v___x_4127_ = lean_box(0);
v_isShared_4128_ = v_isSharedCheck_4142_;
goto v_resetjp_4126_;
}
v_resetjp_4126_:
{
lean_object* v_parentInfo_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; uint8_t v___x_4132_; 
v_parentInfo_4129_ = lean_ctor_get(v_val_4125_, 3);
lean_inc_ref(v_parentInfo_4129_);
lean_dec(v_val_4125_);
v___x_4130_ = lean_unsigned_to_nat(0u);
v___x_4131_ = lean_array_get_size(v_parentInfo_4129_);
v___x_4132_ = lean_nat_dec_lt(v___x_4130_, v___x_4131_);
if (v___x_4132_ == 0)
{
lean_object* v___x_4133_; 
lean_dec_ref(v_parentInfo_4129_);
lean_del_object(v___x_4127_);
lean_dec(v_structName_4122_);
lean_dec(v_declName_4120_);
v___x_4133_ = lean_box(0);
return v___x_4133_;
}
else
{
if (v___x_4132_ == 0)
{
lean_object* v___x_4134_; 
lean_dec_ref(v_parentInfo_4129_);
lean_del_object(v___x_4127_);
lean_dec(v_structName_4122_);
lean_dec(v_declName_4120_);
v___x_4134_ = lean_box(0);
return v___x_4134_;
}
else
{
size_t v___x_4135_; size_t v___x_4136_; uint8_t v___x_4137_; 
v___x_4135_ = ((size_t)0ULL);
v___x_4136_ = lean_usize_of_nat(v___x_4131_);
v___x_4137_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4120_, v_parentInfo_4129_, v___x_4135_, v___x_4136_);
lean_dec_ref(v_parentInfo_4129_);
lean_dec(v_declName_4120_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4138_; 
lean_del_object(v___x_4127_);
lean_dec(v_structName_4122_);
v___x_4138_ = lean_box(0);
return v___x_4138_;
}
else
{
lean_object* v___x_4140_; 
if (v_isShared_4128_ == 0)
{
lean_ctor_set(v___x_4127_, 0, v_structName_4122_);
v___x_4140_ = v___x_4127_;
goto v_reusejp_4139_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v_structName_4122_);
v___x_4140_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4139_;
}
v_reusejp_4139_:
{
return v___x_4140_;
}
}
}
}
}
}
}
v___jp_4143_:
{
uint8_t v___x_4145_; lean_object* v___x_4146_; 
v___x_4145_ = 0;
lean_inc_ref(v_env_4119_);
v___x_4146_ = l_Lean_Environment_findAsync_x3f(v_env_4119_, v___y_4144_, v___x_4145_);
if (lean_obj_tag(v___x_4146_) == 1)
{
lean_object* v_val_4147_; lean_object* v___x_4149_; uint8_t v_isShared_4150_; uint8_t v_isSharedCheck_4160_; 
v_val_4147_ = lean_ctor_get(v___x_4146_, 0);
v_isSharedCheck_4160_ = !lean_is_exclusive(v___x_4146_);
if (v_isSharedCheck_4160_ == 0)
{
v___x_4149_ = v___x_4146_;
v_isShared_4150_ = v_isSharedCheck_4160_;
goto v_resetjp_4148_;
}
else
{
lean_inc(v_val_4147_);
lean_dec(v___x_4146_);
v___x_4149_ = lean_box(0);
v_isShared_4150_ = v_isSharedCheck_4160_;
goto v_resetjp_4148_;
}
v_resetjp_4148_:
{
uint8_t v_kind_4151_; uint8_t v___x_4152_; uint8_t v___x_4153_; 
v_kind_4151_ = lean_ctor_get_uint8(v_val_4147_, sizeof(void*)*3);
v___x_4152_ = 6;
v___x_4153_ = l_Lean_instBEqConstantKind_beq(v_kind_4151_, v___x_4152_);
if (v___x_4153_ == 0)
{
lean_del_object(v___x_4149_);
lean_dec(v_val_4147_);
goto v___jp_4121_;
}
else
{
lean_object* v___x_4154_; 
v___x_4154_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_4147_);
if (lean_obj_tag(v___x_4154_) == 6)
{
lean_object* v_val_4155_; lean_object* v_induct_4156_; lean_object* v___x_4158_; 
lean_dec(v_declName_4120_);
lean_dec_ref(v_env_4119_);
v_val_4155_ = lean_ctor_get(v___x_4154_, 0);
lean_inc_ref(v_val_4155_);
lean_dec_ref_known(v___x_4154_, 1);
v_induct_4156_ = lean_ctor_get(v_val_4155_, 1);
lean_inc(v_induct_4156_);
lean_dec_ref(v_val_4155_);
if (v_isShared_4150_ == 0)
{
lean_ctor_set(v___x_4149_, 0, v_induct_4156_);
v___x_4158_ = v___x_4149_;
goto v_reusejp_4157_;
}
else
{
lean_object* v_reuseFailAlloc_4159_; 
v_reuseFailAlloc_4159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4159_, 0, v_induct_4156_);
v___x_4158_ = v_reuseFailAlloc_4159_;
goto v_reusejp_4157_;
}
v_reusejp_4157_:
{
return v___x_4158_;
}
}
else
{
lean_dec_ref(v___x_4154_);
lean_del_object(v___x_4149_);
goto v___jp_4121_;
}
}
}
}
else
{
lean_dec(v___x_4146_);
goto v___jp_4121_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(lean_object* v_env_4164_, uint8_t v___x_4165_, lean_object* v_n_4166_){
_start:
{
uint8_t v___x_4167_; 
lean_inc(v_n_4166_);
lean_inc_ref(v_env_4164_);
v___x_4167_ = l_Lean_Linter_isDeprecated(v_env_4164_, v_n_4166_);
if (v___x_4167_ == 0)
{
lean_object* v___x_4168_; 
lean_inc_ref(v_env_4164_);
v___x_4168_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_4164_, v_n_4166_);
if (lean_obj_tag(v___x_4168_) == 0)
{
lean_dec_ref(v_env_4164_);
return v___x_4167_;
}
else
{
lean_object* v_val_4169_; uint8_t v___x_4170_; 
v_val_4169_ = lean_ctor_get(v___x_4168_, 0);
lean_inc(v_val_4169_);
lean_dec_ref_known(v___x_4168_, 1);
v___x_4170_ = l_Lean_Linter_isDeprecated(v_env_4164_, v_val_4169_);
return v___x_4170_;
}
}
else
{
lean_dec(v_n_4166_);
lean_dec_ref(v_env_4164_);
return v___x_4165_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed(lean_object* v_env_4171_, lean_object* v___x_4172_, lean_object* v_n_4173_){
_start:
{
uint8_t v___x_3712__boxed_4174_; uint8_t v_res_4175_; lean_object* v_r_4176_; 
v___x_3712__boxed_4174_ = lean_unbox(v___x_4172_);
v_res_4175_ = l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(v_env_4171_, v___x_3712__boxed_4174_, v_n_4173_);
v_r_4176_ = lean_box(v_res_4175_);
return v_r_4176_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1(void){
_start:
{
lean_object* v___x_4178_; lean_object* v___x_4179_; 
v___x_4178_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0));
v___x_4179_ = l_Lean_stringToMessageData(v___x_4178_);
return v___x_4179_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3(void){
_start:
{
lean_object* v___x_4181_; lean_object* v___x_4182_; 
v___x_4181_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2));
v___x_4182_ = l_Lean_stringToMessageData(v___x_4181_);
return v___x_4182_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5(void){
_start:
{
lean_object* v___x_4184_; lean_object* v___x_4185_; 
v___x_4184_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4));
v___x_4185_ = l_Lean_stringToMessageData(v___x_4184_);
return v___x_4185_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7(void){
_start:
{
lean_object* v___x_4187_; lean_object* v___x_4188_; 
v___x_4187_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6));
v___x_4188_ = l_Lean_stringToMessageData(v___x_4187_);
return v___x_4188_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9(void){
_start:
{
lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4190_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8));
v___x_4191_ = l_Lean_stringToMessageData(v___x_4190_);
return v___x_4191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object* v_ref_4192_, lean_object* v_declName_4193_, lean_object* v_attrName_4194_, lean_object* v_removal_x3f_4195_, lean_object* v_a_4196_, lean_object* v_a_4197_, lean_object* v_a_4198_, lean_object* v_a_4199_){
_start:
{
lean_object* v_toCold_4201_; lean_object* v_currRecDepth_4202_; lean_object* v_ref_4203_; uint16_t v_optionFlags_4204_; uint8_t v_suppressElabErrors_4205_; uint8_t v_checkDeprecated_4206_; uint8_t v_isRecordingDeps_4207_; lean_object* v_ref_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v_a_4211_; lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4311_; 
v_toCold_4201_ = lean_ctor_get(v_a_4198_, 0);
v_currRecDepth_4202_ = lean_ctor_get(v_a_4198_, 1);
v_ref_4203_ = lean_ctor_get(v_a_4198_, 2);
v_optionFlags_4204_ = lean_ctor_get_uint16(v_a_4198_, sizeof(void*)*3);
v_suppressElabErrors_4205_ = lean_ctor_get_uint8(v_a_4198_, sizeof(void*)*3 + 2);
v_checkDeprecated_4206_ = lean_ctor_get_uint8(v_a_4198_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4207_ = lean_ctor_get_uint8(v_a_4198_, sizeof(void*)*3 + 4);
v_ref_4208_ = l_Lean_replaceRef(v_ref_4192_, v_ref_4203_);
lean_inc(v_currRecDepth_4202_);
lean_inc_ref(v_toCold_4201_);
v___x_4209_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4209_, 0, v_toCold_4201_);
lean_ctor_set(v___x_4209_, 1, v_currRecDepth_4202_);
lean_ctor_set(v___x_4209_, 2, v_ref_4208_);
lean_ctor_set_uint16(v___x_4209_, sizeof(void*)*3, v_optionFlags_4204_);
lean_ctor_set_uint8(v___x_4209_, sizeof(void*)*3 + 2, v_suppressElabErrors_4205_);
lean_ctor_set_uint8(v___x_4209_, sizeof(void*)*3 + 3, v_checkDeprecated_4206_);
lean_ctor_set_uint8(v___x_4209_, sizeof(void*)*3 + 4, v_isRecordingDeps_4207_);
v___x_4210_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_4196_, v_a_4197_, v___x_4209_, v_a_4199_);
v_a_4211_ = lean_ctor_get(v___x_4210_, 0);
v_isSharedCheck_4311_ = !lean_is_exclusive(v___x_4210_);
if (v_isSharedCheck_4311_ == 0)
{
v___x_4213_ = v___x_4210_;
v_isShared_4214_ = v_isSharedCheck_4311_;
goto v_resetjp_4212_;
}
else
{
lean_inc(v_a_4211_);
lean_dec(v___x_4210_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4311_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___x_4215_; uint8_t v___x_4216_; 
v___x_4215_ = l_Lean_Linter_linter_deprecated;
v___x_4216_ = l_Lean_Linter_getLinterValue(v___x_4215_, v_a_4211_);
lean_dec(v_a_4211_);
if (v___x_4216_ == 0)
{
lean_object* v___x_4217_; lean_object* v___x_4219_; 
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
lean_dec(v_ref_4192_);
v___x_4217_ = lean_box(0);
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 0, v___x_4217_);
v___x_4219_ = v___x_4213_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4220_; 
v_reuseFailAlloc_4220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4220_, 0, v___x_4217_);
v___x_4219_ = v_reuseFailAlloc_4220_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
return v___x_4219_;
}
}
else
{
lean_object* v___x_4221_; lean_object* v___x_4222_; uint8_t v___x_4223_; lean_object* v_hint_4225_; lean_object* v___y_4226_; lean_object* v___y_4227_; lean_object* v___y_4228_; lean_object* v___y_4229_; uint8_t v_a_4250_; 
v___x_4221_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4209_);
v___x_4222_ = l_Lean_Linter_linter_deprecated_automationAttr;
v___x_4223_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___x_4221_, v___x_4222_);
lean_dec_ref(v___x_4221_);
if (v___x_4223_ == 0)
{
lean_object* v___x_4268_; lean_object* v___x_4270_; 
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
lean_dec(v_ref_4192_);
v___x_4268_ = lean_box(0);
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 0, v___x_4268_);
v___x_4270_ = v___x_4213_;
goto v_reusejp_4269_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v___x_4268_);
v___x_4270_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4269_;
}
v_reusejp_4269_:
{
return v___x_4270_;
}
}
else
{
lean_object* v___x_4272_; 
v___x_4272_ = l_Lean_Syntax_getHeadInfo(v_ref_4192_);
if (lean_obj_tag(v___x_4272_) == 0)
{
lean_object* v___x_4273_; lean_object* v_env_4274_; uint8_t v___x_4275_; 
lean_dec_ref_known(v___x_4272_, 4);
v___x_4273_ = lean_st_ref_get(v_a_4199_);
v_env_4274_ = lean_ctor_get(v___x_4273_, 0);
lean_inc_ref_n(v_env_4274_, 2);
lean_dec(v___x_4273_);
lean_inc(v_declName_4193_);
v___x_4275_ = l_Lean_Linter_isDeprecated(v_env_4274_, v_declName_4193_);
if (v___x_4275_ == 0)
{
lean_object* v___x_4276_; lean_object* v___x_4278_; 
lean_dec_ref(v_env_4274_);
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
lean_dec(v_ref_4192_);
v___x_4276_ = lean_box(0);
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 0, v___x_4276_);
v___x_4278_ = v___x_4213_;
goto v_reusejp_4277_;
}
else
{
lean_object* v_reuseFailAlloc_4279_; 
v_reuseFailAlloc_4279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4279_, 0, v___x_4276_);
v___x_4278_ = v_reuseFailAlloc_4279_;
goto v_reusejp_4277_;
}
v_reusejp_4277_:
{
return v___x_4278_;
}
}
else
{
lean_object* v___x_4280_; lean_object* v___f_4281_; lean_object* v___x_4282_; 
lean_del_object(v___x_4213_);
v___x_4280_ = lean_box(v___x_4223_);
v___f_4281_ = lean_alloc_closure((void*)(l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4281_, 0, v_env_4274_);
lean_closure_set(v___f_4281_, 1, v___x_4280_);
lean_inc(v_declName_4193_);
v___x_4282_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_4194_, v___f_4281_, v_declName_4193_, v_ref_4192_, v___x_4209_, v_a_4199_);
if (lean_obj_tag(v___x_4282_) == 0)
{
lean_object* v_a_4283_; lean_object* v___x_4285_; uint8_t v_isShared_4286_; uint8_t v_isSharedCheck_4293_; 
v_a_4283_ = lean_ctor_get(v___x_4282_, 0);
v_isSharedCheck_4293_ = !lean_is_exclusive(v___x_4282_);
if (v_isSharedCheck_4293_ == 0)
{
v___x_4285_ = v___x_4282_;
v_isShared_4286_ = v_isSharedCheck_4293_;
goto v_resetjp_4284_;
}
else
{
lean_inc(v_a_4283_);
lean_dec(v___x_4282_);
v___x_4285_ = lean_box(0);
v_isShared_4286_ = v_isSharedCheck_4293_;
goto v_resetjp_4284_;
}
v_resetjp_4284_:
{
uint8_t v___x_4287_; 
v___x_4287_ = lean_unbox(v_a_4283_);
if (v___x_4287_ == 0)
{
uint8_t v___x_4288_; 
lean_del_object(v___x_4285_);
v___x_4288_ = lean_unbox(v_a_4283_);
lean_dec(v_a_4283_);
v_a_4250_ = v___x_4288_;
goto v___jp_4249_;
}
else
{
lean_object* v___x_4289_; lean_object* v___x_4291_; 
lean_dec(v_a_4283_);
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
v___x_4289_ = lean_box(0);
if (v_isShared_4286_ == 0)
{
lean_ctor_set(v___x_4285_, 0, v___x_4289_);
v___x_4291_ = v___x_4285_;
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
}
}
else
{
lean_object* v_a_4294_; lean_object* v___x_4296_; uint8_t v_isShared_4297_; uint8_t v_isSharedCheck_4306_; 
v_a_4294_ = lean_ctor_get(v___x_4282_, 0);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4282_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4296_ = v___x_4282_;
v_isShared_4297_ = v_isSharedCheck_4306_;
goto v_resetjp_4295_;
}
else
{
lean_inc(v_a_4294_);
lean_dec(v___x_4282_);
v___x_4296_ = lean_box(0);
v_isShared_4297_ = v_isSharedCheck_4306_;
goto v_resetjp_4295_;
}
v_resetjp_4295_:
{
uint8_t v___x_4298_; 
v___x_4298_ = l_Lean_Exception_isInterrupt(v_a_4294_);
if (v___x_4298_ == 0)
{
uint8_t v___x_4299_; 
lean_inc(v_a_4294_);
v___x_4299_ = l_Lean_Exception_isRuntime(v_a_4294_);
if (v___x_4299_ == 0)
{
lean_del_object(v___x_4296_);
lean_dec(v_a_4294_);
v_a_4250_ = v___x_4299_;
goto v___jp_4249_;
}
else
{
lean_object* v___x_4301_; 
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
if (v_isShared_4297_ == 0)
{
v___x_4301_ = v___x_4296_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4302_; 
v_reuseFailAlloc_4302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4302_, 0, v_a_4294_);
v___x_4301_ = v_reuseFailAlloc_4302_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
return v___x_4301_;
}
}
}
else
{
lean_object* v___x_4304_; 
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
if (v_isShared_4297_ == 0)
{
v___x_4304_ = v___x_4296_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v_a_4294_);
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
}
}
else
{
lean_object* v___x_4307_; lean_object* v___x_4309_; 
lean_dec(v___x_4272_);
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_removal_x3f_4195_);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
lean_dec(v_ref_4192_);
v___x_4307_ = lean_box(0);
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 0, v___x_4307_);
v___x_4309_ = v___x_4213_;
goto v_reusejp_4308_;
}
else
{
lean_object* v_reuseFailAlloc_4310_; 
v_reuseFailAlloc_4310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4310_, 0, v___x_4307_);
v___x_4309_ = v_reuseFailAlloc_4310_;
goto v_reusejp_4308_;
}
v_reusejp_4308_:
{
return v___x_4309_;
}
}
}
v___jp_4224_:
{
lean_object* v_name_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; 
v_name_4230_ = lean_ctor_get(v___x_4222_, 0);
v___x_4231_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4232_ = l_Lean_MessageData_ofConstName(v_declName_4193_, v___x_4223_);
v___x_4233_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4233_, 0, v___x_4231_);
lean_ctor_set(v___x_4233_, 1, v___x_4232_);
v___x_4234_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1);
v___x_4235_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4235_, 0, v___x_4233_);
lean_ctor_set(v___x_4235_, 1, v___x_4234_);
v___x_4236_ = l_Lean_MessageData_ofName(v_attrName_4194_);
v___x_4237_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4237_, 0, v___x_4235_);
lean_ctor_set(v___x_4237_, 1, v___x_4236_);
v___x_4238_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3);
v___x_4239_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4239_, 0, v___x_4237_);
lean_ctor_set(v___x_4239_, 1, v___x_4238_);
v___x_4240_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4240_, 0, v___x_4239_);
lean_ctor_set(v___x_4240_, 1, v_hint_4225_);
v___x_4241_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5);
lean_inc(v_name_4230_);
v___x_4242_ = l_Lean_MessageData_ofName(v_name_4230_);
v___x_4243_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4243_, 0, v___x_4241_);
lean_ctor_set(v___x_4243_, 1, v___x_4242_);
v___x_4244_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7);
v___x_4245_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4245_, 0, v___x_4243_);
lean_ctor_set(v___x_4245_, 1, v___x_4244_);
v___x_4246_ = l_Lean_MessageData_note(v___x_4245_);
v___x_4247_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4247_, 0, v___x_4240_);
lean_ctor_set(v___x_4247_, 1, v___x_4246_);
v___x_4248_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6_spec__13_spec__22_spec__28_spec__34_spec__40(v___x_4247_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_);
lean_dec_ref(v___y_4228_);
return v___x_4248_;
}
v___jp_4249_:
{
if (lean_obj_tag(v_removal_x3f_4195_) == 0)
{
lean_object* v___x_4251_; 
v___x_4251_ = l_Lean_MessageData_nil;
v_hint_4225_ = v___x_4251_;
v___y_4226_ = v_a_4196_;
v___y_4227_ = v_a_4197_;
v___y_4228_ = v___x_4209_;
v___y_4229_ = v_a_4199_;
goto v___jp_4224_;
}
else
{
lean_object* v_val_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v_val_4252_ = lean_ctor_get(v_removal_x3f_4195_, 0);
lean_inc(v_val_4252_);
lean_dec_ref_known(v_removal_x3f_4195_, 1);
v___x_4253_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9);
v___x_4254_ = lean_unsigned_to_nat(1u);
v___x_4255_ = lean_mk_empty_array_with_capacity(v___x_4254_);
v___x_4256_ = lean_array_push(v___x_4255_, v_val_4252_);
v___x_4257_ = lean_box(0);
v___x_4258_ = l_Lean_MessageData_hint(v___x_4253_, v___x_4256_, v___x_4257_, v___x_4257_, v_a_4250_, v___x_4209_, v_a_4199_);
lean_dec_ref(v___x_4256_);
if (lean_obj_tag(v___x_4258_) == 0)
{
lean_object* v_a_4259_; 
v_a_4259_ = lean_ctor_get(v___x_4258_, 0);
lean_inc(v_a_4259_);
lean_dec_ref_known(v___x_4258_, 1);
v_hint_4225_ = v_a_4259_;
v___y_4226_ = v_a_4196_;
v___y_4227_ = v_a_4197_;
v___y_4228_ = v___x_4209_;
v___y_4229_ = v_a_4199_;
goto v___jp_4224_;
}
else
{
lean_object* v_a_4260_; lean_object* v___x_4262_; uint8_t v_isShared_4263_; uint8_t v_isSharedCheck_4267_; 
lean_dec_ref_known(v___x_4209_, 3);
lean_dec(v_attrName_4194_);
lean_dec(v_declName_4193_);
v_a_4260_ = lean_ctor_get(v___x_4258_, 0);
v_isSharedCheck_4267_ = !lean_is_exclusive(v___x_4258_);
if (v_isSharedCheck_4267_ == 0)
{
v___x_4262_ = v___x_4258_;
v_isShared_4263_ = v_isSharedCheck_4267_;
goto v_resetjp_4261_;
}
else
{
lean_inc(v_a_4260_);
lean_dec(v___x_4258_);
v___x_4262_ = lean_box(0);
v_isShared_4263_ = v_isSharedCheck_4267_;
goto v_resetjp_4261_;
}
v_resetjp_4261_:
{
lean_object* v___x_4265_; 
if (v_isShared_4263_ == 0)
{
v___x_4265_ = v___x_4262_;
goto v_reusejp_4264_;
}
else
{
lean_object* v_reuseFailAlloc_4266_; 
v_reuseFailAlloc_4266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4266_, 0, v_a_4260_);
v___x_4265_ = v_reuseFailAlloc_4266_;
goto v_reusejp_4264_;
}
v_reusejp_4264_:
{
return v___x_4265_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object* v_ref_4312_, lean_object* v_declName_4313_, lean_object* v_attrName_4314_, lean_object* v_removal_x3f_4315_, lean_object* v_a_4316_, lean_object* v_a_4317_, lean_object* v_a_4318_, lean_object* v_a_4319_, lean_object* v_a_4320_){
_start:
{
lean_object* v_res_4321_; 
v_res_4321_ = l_Lean_Linter_checkDeprecatedAutomationAttr(v_ref_4312_, v_declName_4313_, v_attrName_4314_, v_removal_x3f_4315_, v_a_4316_, v_a_4317_, v_a_4318_, v_a_4319_);
lean_dec(v_a_4319_);
lean_dec_ref(v_a_4318_);
lean_dec(v_a_4317_);
lean_dec_ref(v_a_4316_);
return v_res_4321_;
}
}
static uint64_t _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4328_; uint64_t v___x_4329_; 
v___x_4328_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4329_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4328_);
return v___x_4329_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; 
v___x_4330_ = lean_uint64_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4331_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4332_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4332_, 0, v___x_4331_);
lean_ctor_set_uint64(v___x_4332_, sizeof(void*)*1, v___x_4330_);
return v___x_4332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object* v___x_4333_, lean_object* v_ref_4334_, lean_object* v_declName_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_){
_start:
{
lean_object* v___x_4339_; uint8_t v___x_4340_; uint8_t v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; 
v___x_4339_ = lean_box(1);
v___x_4340_ = 0;
v___x_4341_ = 1;
v___x_4342_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4343_ = lean_unsigned_to_nat(0u);
v___x_4344_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_4345_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4346_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_4347_ = lean_box(0);
lean_inc(v___x_4333_);
v___x_4348_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4348_, 0, v___x_4342_);
lean_ctor_set(v___x_4348_, 1, v___x_4333_);
lean_ctor_set(v___x_4348_, 2, v___x_4345_);
lean_ctor_set(v___x_4348_, 3, v___x_4346_);
lean_ctor_set(v___x_4348_, 4, v___x_4347_);
lean_ctor_set(v___x_4348_, 5, v___x_4343_);
lean_ctor_set(v___x_4348_, 6, v___x_4347_);
lean_ctor_set_uint8(v___x_4348_, sizeof(void*)*7, v___x_4340_);
lean_ctor_set_uint8(v___x_4348_, sizeof(void*)*7 + 1, v___x_4340_);
lean_ctor_set_uint8(v___x_4348_, sizeof(void*)*7 + 2, v___x_4340_);
lean_ctor_set_uint8(v___x_4348_, sizeof(void*)*7 + 3, v___x_4341_);
v___x_4349_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4350_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4351_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4352_, 0, v___x_4349_);
lean_ctor_set(v___x_4352_, 1, v___x_4350_);
lean_ctor_set(v___x_4352_, 2, v___x_4333_);
lean_ctor_set(v___x_4352_, 3, v___x_4344_);
lean_ctor_set(v___x_4352_, 4, v___x_4351_);
v___x_4353_ = lean_st_mk_ref(v___x_4352_);
v___x_4354_ = l_Lean_Linter_checkDeprecatedAt(v_ref_4334_, v_declName_4335_, v___x_4339_, v___x_4348_, v___x_4353_, v___y_4336_, v___y_4337_);
lean_dec_ref_known(v___x_4348_, 7);
if (lean_obj_tag(v___x_4354_) == 0)
{
lean_object* v_a_4355_; lean_object* v___x_4357_; uint8_t v_isShared_4358_; uint8_t v_isSharedCheck_4363_; 
v_a_4355_ = lean_ctor_get(v___x_4354_, 0);
v_isSharedCheck_4363_ = !lean_is_exclusive(v___x_4354_);
if (v_isSharedCheck_4363_ == 0)
{
v___x_4357_ = v___x_4354_;
v_isShared_4358_ = v_isSharedCheck_4363_;
goto v_resetjp_4356_;
}
else
{
lean_inc(v_a_4355_);
lean_dec(v___x_4354_);
v___x_4357_ = lean_box(0);
v_isShared_4358_ = v_isSharedCheck_4363_;
goto v_resetjp_4356_;
}
v_resetjp_4356_:
{
lean_object* v___x_4359_; lean_object* v___x_4361_; 
v___x_4359_ = lean_st_ref_get(v___x_4353_);
lean_dec(v___x_4353_);
lean_dec(v___x_4359_);
if (v_isShared_4358_ == 0)
{
v___x_4361_ = v___x_4357_;
goto v_reusejp_4360_;
}
else
{
lean_object* v_reuseFailAlloc_4362_; 
v_reuseFailAlloc_4362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4362_, 0, v_a_4355_);
v___x_4361_ = v_reuseFailAlloc_4362_;
goto v_reusejp_4360_;
}
v_reusejp_4360_:
{
return v___x_4361_;
}
}
}
else
{
lean_dec(v___x_4353_);
return v___x_4354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v___x_4364_, lean_object* v_ref_4365_, lean_object* v_declName_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_){
_start:
{
lean_object* v_res_4370_; 
v_res_4370_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(v___x_4364_, v_ref_4365_, v_declName_4366_, v___y_4367_, v___y_4368_);
lean_dec(v___y_4368_);
lean_dec_ref(v___y_4367_);
lean_dec(v_ref_4365_);
return v_res_4370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; 
v___f_4374_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4375_ = l_Lean_Core_checkDeprecatedAtRef;
v___x_4376_ = lean_box(0);
v___x_4377_ = lean_st_ref_swap(v___x_4375_, v___f_4374_);
lean_dec(v___x_4377_);
v___x_4378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4378_, 0, v___x_4376_);
return v___x_4378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v_a_4379_){
_start:
{
lean_object* v_res_4380_; 
v_res_4380_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
return v_res_4380_;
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
