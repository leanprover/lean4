// Lean compiler output
// Module: Lean.Elab.DeprecatedSyntax.Basic
// Imports: public import Lean.MonadEnv public import Lean.Linter.Init public import Lean.Elab.Util import Lean.Meta.Hint import Lean.Elab.DeprecatedSyntax.FormatReplacement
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_Lean_Core_shouldCheckDeprecated___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Parser_getSyntaxNodeKindCategories(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object*, uint8_t, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isAtom(lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Syntax_find_x3f(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
lean_object* l_Lean_Environment_evalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_meta_restrict;
extern lean_object* l_Lean_Elab_abortCommandExceptionId;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_unsetTrailing(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object*);
lean_object* l_Lean_Elab_DeprecatedSyntax_formatReplacement(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "syntax"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(227, 99, 57, 49, 46, 156, 253, 187)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(214, 149, 21, 131, 183, 70, 101, 25)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "if true, generate warnings when deprecated syntax is used"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(248, 165, 85, 201, 27, 48, 185, 203)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(73, 92, 249, 154, 145, 175, 141, 131)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_deprecated_syntax;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "deprecatedSyntaxExt"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 151, 2, 103, 84, 175, 195, 226)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_deprecatedSyntaxExt;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "deprecatedSyntaxReplacementExt"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(86, 133, 149, 127, 150, 83, 233, 160)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_deprecatedSyntaxReplacementExt;
static lean_once_cell_t l_Lean_Elab_isDeprecatedSyntax___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_isDeprecatedSyntax___closed__0;
static lean_once_cell_t l_Lean_Elab_isDeprecatedSyntax___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_isDeprecatedSyntax___closed__1;
static lean_once_cell_t l_Lean_Elab_isDeprecatedSyntax___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_isDeprecatedSyntax___closed__2;
LEAN_EXPORT uint8_t l_Lean_Elab_isDeprecatedSyntax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_isDeprecatedSyntax___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Macro"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 205, 218, 0, 241, 122, 66, 251)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0;
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0_value;
static const lean_ctor_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__19_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__20_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__21 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__21_value;
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Replace the deprecated syntax:"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__5_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "syntax `"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__0 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__1;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` has been deprecated"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__2 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__2_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__3;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "macro `"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__4 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__4_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__5;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "` produces deprecated syntax `"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__6 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__6_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__7;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__8 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__8_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__9;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " produces deprecated syntax `"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__10 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__10_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__11;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " (expanded from `"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__12 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__12_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__13;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`)"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__14 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__14_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__15;
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "quotation uses deprecated syntax `"};
static const lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0 = (const lean_object*)&l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_29_, lean_object* v_decl_30_, lean_object* v_ref_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(v_name_29_, v_decl_30_, v_ref_31_);
lean_dec_ref(v_decl_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_56_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_));
v___x_57_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_));
v___x_58_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_));
v___x_59_ = l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(v___x_56_, v___x_57_, v___x_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4____boxed(lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_();
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(lean_object* v_m_62_, lean_object* v_e_63_){
_start:
{
lean_object* v_kind_64_; lean_object* v___x_65_; 
v_kind_64_ = lean_ctor_get(v_e_63_, 0);
lean_inc(v_kind_64_);
v___x_65_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_kind_64_, v_e_63_, v_m_62_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(lean_object* v_es_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lean_array_mk(v_es_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_68_, size_t v_i_69_, size_t v_stop_70_, lean_object* v_b_71_){
_start:
{
uint8_t v___x_72_; 
v___x_72_ = lean_usize_dec_eq(v_i_69_, v_stop_70_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v_kind_74_; lean_object* v___x_75_; size_t v___x_76_; size_t v___x_77_; 
v___x_73_ = lean_array_uget_borrowed(v_as_68_, v_i_69_);
v_kind_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v___x_73_);
lean_inc(v_kind_74_);
v___x_75_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_kind_74_, v___x_73_, v_b_71_);
v___x_76_ = ((size_t)1ULL);
v___x_77_ = lean_usize_add(v_i_69_, v___x_76_);
v_i_69_ = v___x_77_;
v_b_71_ = v___x_75_;
goto _start;
}
else
{
return v_b_71_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_79_, lean_object* v_i_80_, lean_object* v_stop_81_, lean_object* v_b_82_){
_start:
{
size_t v_i_boxed_83_; size_t v_stop_boxed_84_; lean_object* v_res_85_; 
v_i_boxed_83_ = lean_unbox_usize(v_i_80_);
lean_dec(v_i_80_);
v_stop_boxed_84_ = lean_unbox_usize(v_stop_81_);
lean_dec(v_stop_81_);
v_res_85_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(v_as_79_, v_i_boxed_83_, v_stop_boxed_84_, v_b_82_);
lean_dec_ref(v_as_79_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_86_, size_t v_i_87_, size_t v_stop_88_, lean_object* v_b_89_){
_start:
{
lean_object* v___y_91_; uint8_t v___x_95_; 
v___x_95_ = lean_usize_dec_eq(v_i_87_, v_stop_88_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_96_ = lean_array_uget_borrowed(v_as_86_, v_i_87_);
v___x_97_ = lean_unsigned_to_nat(0u);
v___x_98_ = lean_array_get_size(v___x_96_);
v___x_99_ = lean_nat_dec_lt(v___x_97_, v___x_98_);
if (v___x_99_ == 0)
{
v___y_91_ = v_b_89_;
goto v___jp_90_;
}
else
{
size_t v___x_100_; size_t v___x_101_; lean_object* v___x_102_; 
v___x_100_ = ((size_t)0ULL);
v___x_101_ = lean_usize_of_nat(v___x_98_);
v___x_102_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(v___x_96_, v___x_100_, v___x_101_, v_b_89_);
v___y_91_ = v___x_102_;
goto v___jp_90_;
}
}
else
{
return v_b_89_;
}
v___jp_90_:
{
size_t v___x_92_; size_t v___x_93_; 
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_add(v_i_87_, v___x_92_);
v_i_87_ = v___x_93_;
v_b_89_ = v___y_91_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_103_, lean_object* v_i_104_, lean_object* v_stop_105_, lean_object* v_b_106_){
_start:
{
size_t v_i_boxed_107_; size_t v_stop_boxed_108_; lean_object* v_res_109_; 
v_i_boxed_107_ = lean_unbox_usize(v_i_104_);
lean_dec(v_i_104_);
v_stop_boxed_108_ = lean_unbox_usize(v_stop_105_);
lean_dec(v_stop_105_);
v_res_109_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(v_as_103_, v_i_boxed_107_, v_stop_boxed_108_, v_b_106_);
lean_dec_ref(v_as_103_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0(lean_object* v_initState_110_, lean_object* v_as_111_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_array_get_size(v_as_111_);
v___x_114_ = lean_nat_dec_lt(v___x_112_, v___x_113_);
if (v___x_114_ == 0)
{
return v_initState_110_;
}
else
{
size_t v___x_115_; size_t v___x_116_; lean_object* v___x_117_; 
v___x_115_ = ((size_t)0ULL);
v___x_116_ = lean_usize_of_nat(v___x_113_);
v___x_117_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(v_as_111_, v___x_115_, v___x_116_, v_initState_110_);
return v___x_117_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_118_, lean_object* v_as_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0(v_initState_118_, v_as_119_);
lean_dec_ref(v_as_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_));
v___x_141_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2____boxed(lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_();
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(lean_object* v_k_144_, lean_object* v_t_145_){
_start:
{
if (lean_obj_tag(v_t_145_) == 0)
{
lean_object* v_k_146_; lean_object* v_v_147_; lean_object* v_l_148_; lean_object* v_r_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_803_; 
v_k_146_ = lean_ctor_get(v_t_145_, 1);
v_v_147_ = lean_ctor_get(v_t_145_, 2);
v_l_148_ = lean_ctor_get(v_t_145_, 3);
v_r_149_ = lean_ctor_get(v_t_145_, 4);
v_isSharedCheck_803_ = !lean_is_exclusive(v_t_145_);
if (v_isSharedCheck_803_ == 0)
{
lean_object* v_unused_804_; 
v_unused_804_ = lean_ctor_get(v_t_145_, 0);
lean_dec(v_unused_804_);
v___x_151_ = v_t_145_;
v_isShared_152_ = v_isSharedCheck_803_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_r_149_);
lean_inc(v_l_148_);
lean_inc(v_v_147_);
lean_inc(v_k_146_);
lean_dec(v_t_145_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_803_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
uint8_t v___x_153_; 
v___x_153_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_144_, v_k_146_);
switch(v___x_153_)
{
case 0:
{
lean_object* v_impl_154_; lean_object* v___x_155_; 
v_impl_154_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_144_, v_l_148_);
v___x_155_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_154_) == 0)
{
if (lean_obj_tag(v_r_149_) == 0)
{
lean_object* v_size_156_; lean_object* v_size_157_; lean_object* v_k_158_; lean_object* v_v_159_; lean_object* v_l_160_; lean_object* v_r_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v_size_156_ = lean_ctor_get(v_impl_154_, 0);
v_size_157_ = lean_ctor_get(v_r_149_, 0);
v_k_158_ = lean_ctor_get(v_r_149_, 1);
v_v_159_ = lean_ctor_get(v_r_149_, 2);
v_l_160_ = lean_ctor_get(v_r_149_, 3);
lean_inc(v_l_160_);
v_r_161_ = lean_ctor_get(v_r_149_, 4);
v___x_162_ = lean_unsigned_to_nat(3u);
v___x_163_ = lean_nat_mul(v___x_162_, v_size_156_);
v___x_164_ = lean_nat_dec_lt(v___x_163_, v_size_157_);
lean_dec(v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_168_; 
lean_dec(v_l_160_);
v___x_165_ = lean_nat_add(v___x_155_, v_size_156_);
v___x_166_ = lean_nat_add(v___x_165_, v_size_157_);
lean_dec(v___x_165_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 3, v_impl_154_);
lean_ctor_set(v___x_151_, 0, v___x_166_);
v___x_168_ = v___x_151_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_impl_154_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_r_149_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
else
{
lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_233_; 
lean_inc(v_r_161_);
lean_inc(v_v_159_);
lean_inc(v_k_158_);
lean_inc(v_size_157_);
v_isSharedCheck_233_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_233_ == 0)
{
lean_object* v_unused_234_; lean_object* v_unused_235_; lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; 
v_unused_234_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_234_);
v_unused_235_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_235_);
v_unused_236_ = lean_ctor_get(v_r_149_, 2);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_r_149_, 1);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_r_149_, 0);
lean_dec(v_unused_238_);
v___x_171_ = v_r_149_;
v_isShared_172_ = v_isSharedCheck_233_;
goto v_resetjp_170_;
}
else
{
lean_dec(v_r_149_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_233_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v_size_173_; lean_object* v_k_174_; lean_object* v_v_175_; lean_object* v_l_176_; lean_object* v_r_177_; lean_object* v_size_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_size_173_ = lean_ctor_get(v_l_160_, 0);
v_k_174_ = lean_ctor_get(v_l_160_, 1);
v_v_175_ = lean_ctor_get(v_l_160_, 2);
v_l_176_ = lean_ctor_get(v_l_160_, 3);
v_r_177_ = lean_ctor_get(v_l_160_, 4);
v_size_178_ = lean_ctor_get(v_r_161_, 0);
v___x_179_ = lean_unsigned_to_nat(2u);
v___x_180_ = lean_nat_mul(v___x_179_, v_size_178_);
v___x_181_ = lean_nat_dec_lt(v_size_173_, v___x_180_);
lean_dec(v___x_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_209_; 
lean_inc(v_r_177_);
lean_inc(v_l_176_);
lean_inc(v_v_175_);
lean_inc(v_k_174_);
v_isSharedCheck_209_ = !lean_is_exclusive(v_l_160_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; lean_object* v_unused_211_; lean_object* v_unused_212_; lean_object* v_unused_213_; lean_object* v_unused_214_; 
v_unused_210_ = lean_ctor_get(v_l_160_, 4);
lean_dec(v_unused_210_);
v_unused_211_ = lean_ctor_get(v_l_160_, 3);
lean_dec(v_unused_211_);
v_unused_212_ = lean_ctor_get(v_l_160_, 2);
lean_dec(v_unused_212_);
v_unused_213_ = lean_ctor_get(v_l_160_, 1);
lean_dec(v_unused_213_);
v_unused_214_ = lean_ctor_get(v_l_160_, 0);
lean_dec(v_unused_214_);
v___x_183_ = v_l_160_;
v_isShared_184_ = v_isSharedCheck_209_;
goto v_resetjp_182_;
}
else
{
lean_dec(v_l_160_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_209_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_190_; lean_object* v___y_199_; 
v___x_185_ = lean_nat_add(v___x_155_, v_size_156_);
v___x_186_ = lean_nat_add(v___x_185_, v_size_157_);
lean_dec(v_size_157_);
if (lean_obj_tag(v_l_176_) == 0)
{
lean_object* v_size_207_; 
v_size_207_ = lean_ctor_get(v_l_176_, 0);
lean_inc(v_size_207_);
v___y_199_ = v_size_207_;
goto v___jp_198_;
}
else
{
lean_object* v___x_208_; 
v___x_208_ = lean_unsigned_to_nat(0u);
v___y_199_ = v___x_208_;
goto v___jp_198_;
}
v___jp_187_:
{
lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_191_ = lean_nat_add(v___y_189_, v___y_190_);
lean_dec(v___y_190_);
lean_dec(v___y_189_);
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 4, v_r_161_);
lean_ctor_set(v___x_183_, 3, v_r_177_);
lean_ctor_set(v___x_183_, 2, v_v_159_);
lean_ctor_set(v___x_183_, 1, v_k_158_);
lean_ctor_set(v___x_183_, 0, v___x_191_);
v___x_193_ = v___x_183_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_k_158_);
lean_ctor_set(v_reuseFailAlloc_197_, 2, v_v_159_);
lean_ctor_set(v_reuseFailAlloc_197_, 3, v_r_177_);
lean_ctor_set(v_reuseFailAlloc_197_, 4, v_r_161_);
v___x_193_ = v_reuseFailAlloc_197_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_195_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 4, v___x_193_);
lean_ctor_set(v___x_171_, 3, v___y_188_);
lean_ctor_set(v___x_171_, 2, v_v_175_);
lean_ctor_set(v___x_171_, 1, v_k_174_);
lean_ctor_set(v___x_171_, 0, v___x_186_);
v___x_195_ = v___x_171_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_k_174_);
lean_ctor_set(v_reuseFailAlloc_196_, 2, v_v_175_);
lean_ctor_set(v_reuseFailAlloc_196_, 3, v___y_188_);
lean_ctor_set(v_reuseFailAlloc_196_, 4, v___x_193_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
v___jp_198_:
{
lean_object* v___x_200_; lean_object* v___x_202_; 
v___x_200_ = lean_nat_add(v___x_185_, v___y_199_);
lean_dec(v___y_199_);
lean_dec(v___x_185_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_l_176_);
lean_ctor_set(v___x_151_, 3, v_impl_154_);
lean_ctor_set(v___x_151_, 0, v___x_200_);
v___x_202_ = v___x_151_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_200_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v_impl_154_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v_l_176_);
v___x_202_ = v_reuseFailAlloc_206_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v___x_203_; 
v___x_203_ = lean_nat_add(v___x_155_, v_size_178_);
if (lean_obj_tag(v_r_177_) == 0)
{
lean_object* v_size_204_; 
v_size_204_ = lean_ctor_get(v_r_177_, 0);
lean_inc(v_size_204_);
v___y_188_ = v___x_202_;
v___y_189_ = v___x_203_;
v___y_190_ = v_size_204_;
goto v___jp_187_;
}
else
{
lean_object* v___x_205_; 
v___x_205_ = lean_unsigned_to_nat(0u);
v___y_188_ = v___x_202_;
v___y_189_ = v___x_203_;
v___y_190_ = v___x_205_;
goto v___jp_187_;
}
}
}
}
}
else
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
lean_del_object(v___x_151_);
v___x_215_ = lean_nat_add(v___x_155_, v_size_156_);
v___x_216_ = lean_nat_add(v___x_215_, v_size_157_);
lean_dec(v_size_157_);
v___x_217_ = lean_nat_add(v___x_215_, v_size_173_);
lean_dec(v___x_215_);
lean_inc_ref(v_impl_154_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 4, v_l_160_);
lean_ctor_set(v___x_171_, 3, v_impl_154_);
lean_ctor_set(v___x_171_, 2, v_v_147_);
lean_ctor_set(v___x_171_, 1, v_k_146_);
lean_ctor_set(v___x_171_, 0, v___x_217_);
v___x_219_ = v___x_171_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_impl_154_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v_l_160_);
v___x_219_ = v_reuseFailAlloc_232_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_226_; 
v_isSharedCheck_226_ = !lean_is_exclusive(v_impl_154_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; lean_object* v_unused_228_; lean_object* v_unused_229_; lean_object* v_unused_230_; lean_object* v_unused_231_; 
v_unused_227_ = lean_ctor_get(v_impl_154_, 4);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_impl_154_, 3);
lean_dec(v_unused_228_);
v_unused_229_ = lean_ctor_get(v_impl_154_, 2);
lean_dec(v_unused_229_);
v_unused_230_ = lean_ctor_get(v_impl_154_, 1);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_impl_154_, 0);
lean_dec(v_unused_231_);
v___x_221_ = v_impl_154_;
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
else
{
lean_dec(v_impl_154_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_224_; 
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 4, v_r_161_);
lean_ctor_set(v___x_221_, 3, v___x_219_);
lean_ctor_set(v___x_221_, 2, v_v_159_);
lean_ctor_set(v___x_221_, 1, v_k_158_);
lean_ctor_set(v___x_221_, 0, v___x_216_);
v___x_224_ = v___x_221_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_k_158_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_v_159_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_r_161_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_239_; lean_object* v___x_240_; lean_object* v___x_242_; 
v_size_239_ = lean_ctor_get(v_impl_154_, 0);
v___x_240_ = lean_nat_add(v___x_155_, v_size_239_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 3, v_impl_154_);
lean_ctor_set(v___x_151_, 0, v___x_240_);
v___x_242_ = v___x_151_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_243_, 3, v_impl_154_);
lean_ctor_set(v_reuseFailAlloc_243_, 4, v_r_149_);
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
if (lean_obj_tag(v_r_149_) == 0)
{
lean_object* v_l_244_; 
v_l_244_ = lean_ctor_get(v_r_149_, 3);
lean_inc(v_l_244_);
if (lean_obj_tag(v_l_244_) == 0)
{
lean_object* v_r_245_; 
v_r_245_ = lean_ctor_get(v_r_149_, 4);
lean_inc(v_r_245_);
if (lean_obj_tag(v_r_245_) == 0)
{
lean_object* v_size_246_; lean_object* v_k_247_; lean_object* v_v_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_261_; 
v_size_246_ = lean_ctor_get(v_r_149_, 0);
v_k_247_ = lean_ctor_get(v_r_149_, 1);
v_v_248_ = lean_ctor_get(v_r_149_, 2);
v_isSharedCheck_261_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_262_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_263_);
v___x_250_ = v_r_149_;
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_v_248_);
lean_inc(v_k_247_);
lean_inc(v_size_246_);
lean_dec(v_r_149_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_size_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_256_; 
v_size_252_ = lean_ctor_get(v_l_244_, 0);
v___x_253_ = lean_nat_add(v___x_155_, v_size_246_);
lean_dec(v_size_246_);
v___x_254_ = lean_nat_add(v___x_155_, v_size_252_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 4, v_l_244_);
lean_ctor_set(v___x_250_, 3, v_impl_154_);
lean_ctor_set(v___x_250_, 2, v_v_147_);
lean_ctor_set(v___x_250_, 1, v_k_146_);
lean_ctor_set(v___x_250_, 0, v___x_254_);
v___x_256_ = v___x_250_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_impl_154_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_l_244_);
v___x_256_ = v_reuseFailAlloc_260_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_258_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_r_245_);
lean_ctor_set(v___x_151_, 3, v___x_256_);
lean_ctor_set(v___x_151_, 2, v_v_248_);
lean_ctor_set(v___x_151_, 1, v_k_247_);
lean_ctor_set(v___x_151_, 0, v___x_253_);
v___x_258_ = v___x_151_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_k_247_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_v_248_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v_r_245_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
else
{
lean_object* v_k_264_; lean_object* v_v_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_288_; 
v_k_264_ = lean_ctor_get(v_r_149_, 1);
v_v_265_ = lean_ctor_get(v_r_149_, 2);
v_isSharedCheck_288_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_288_ == 0)
{
lean_object* v_unused_289_; lean_object* v_unused_290_; lean_object* v_unused_291_; 
v_unused_289_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_289_);
v_unused_290_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_290_);
v_unused_291_ = lean_ctor_get(v_r_149_, 0);
lean_dec(v_unused_291_);
v___x_267_ = v_r_149_;
v_isShared_268_ = v_isSharedCheck_288_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_v_265_);
lean_inc(v_k_264_);
lean_dec(v_r_149_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_288_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v_k_269_; lean_object* v_v_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_284_; 
v_k_269_ = lean_ctor_get(v_l_244_, 1);
v_v_270_ = lean_ctor_get(v_l_244_, 2);
v_isSharedCheck_284_ = !lean_is_exclusive(v_l_244_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; lean_object* v_unused_286_; lean_object* v_unused_287_; 
v_unused_285_ = lean_ctor_get(v_l_244_, 4);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_l_244_, 3);
lean_dec(v_unused_286_);
v_unused_287_ = lean_ctor_get(v_l_244_, 0);
lean_dec(v_unused_287_);
v___x_272_ = v_l_244_;
v_isShared_273_ = v_isSharedCheck_284_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_v_270_);
lean_inc(v_k_269_);
lean_dec(v_l_244_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_284_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_274_ = lean_unsigned_to_nat(3u);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 4, v_r_245_);
lean_ctor_set(v___x_272_, 3, v_r_245_);
lean_ctor_set(v___x_272_, 2, v_v_147_);
lean_ctor_set(v___x_272_, 1, v_k_146_);
lean_ctor_set(v___x_272_, 0, v___x_155_);
v___x_276_ = v___x_272_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_283_, 3, v_r_245_);
lean_ctor_set(v_reuseFailAlloc_283_, 4, v_r_245_);
v___x_276_ = v_reuseFailAlloc_283_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_278_; 
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 3, v_r_245_);
lean_ctor_set(v___x_267_, 0, v___x_155_);
v___x_278_ = v___x_267_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v_k_264_);
lean_ctor_set(v_reuseFailAlloc_282_, 2, v_v_265_);
lean_ctor_set(v_reuseFailAlloc_282_, 3, v_r_245_);
lean_ctor_set(v_reuseFailAlloc_282_, 4, v_r_245_);
v___x_278_ = v_reuseFailAlloc_282_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
lean_object* v___x_280_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v___x_278_);
lean_ctor_set(v___x_151_, 3, v___x_276_);
lean_ctor_set(v___x_151_, 2, v_v_270_);
lean_ctor_set(v___x_151_, 1, v_k_269_);
lean_ctor_set(v___x_151_, 0, v___x_274_);
v___x_280_ = v___x_151_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_281_, 1, v_k_269_);
lean_ctor_set(v_reuseFailAlloc_281_, 2, v_v_270_);
lean_ctor_set(v_reuseFailAlloc_281_, 3, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_281_, 4, v___x_278_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_292_; 
v_r_292_ = lean_ctor_get(v_r_149_, 4);
lean_inc(v_r_292_);
if (lean_obj_tag(v_r_292_) == 0)
{
lean_object* v_k_293_; lean_object* v_v_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_305_; 
v_k_293_ = lean_ctor_get(v_r_149_, 1);
v_v_294_ = lean_ctor_get(v_r_149_, 2);
v_isSharedCheck_305_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; lean_object* v_unused_308_; 
v_unused_306_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_r_149_, 0);
lean_dec(v_unused_308_);
v___x_296_ = v_r_149_;
v_isShared_297_ = v_isSharedCheck_305_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_v_294_);
lean_inc(v_k_293_);
lean_dec(v_r_149_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_305_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_298_ = lean_unsigned_to_nat(3u);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 4, v_l_244_);
lean_ctor_set(v___x_296_, 2, v_v_147_);
lean_ctor_set(v___x_296_, 1, v_k_146_);
lean_ctor_set(v___x_296_, 0, v___x_155_);
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v_l_244_);
lean_ctor_set(v_reuseFailAlloc_304_, 4, v_l_244_);
v___x_300_ = v_reuseFailAlloc_304_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_302_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_r_292_);
lean_ctor_set(v___x_151_, 3, v___x_300_);
lean_ctor_set(v___x_151_, 2, v_v_294_);
lean_ctor_set(v___x_151_, 1, v_k_293_);
lean_ctor_set(v___x_151_, 0, v___x_298_);
v___x_302_ = v___x_151_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v_k_293_);
lean_ctor_set(v_reuseFailAlloc_303_, 2, v_v_294_);
lean_ctor_set(v_reuseFailAlloc_303_, 3, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_303_, 4, v_r_292_);
v___x_302_ = v_reuseFailAlloc_303_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
return v___x_302_;
}
}
}
}
else
{
lean_object* v_size_309_; lean_object* v_k_310_; lean_object* v_v_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_322_; 
v_size_309_ = lean_ctor_get(v_r_149_, 0);
v_k_310_ = lean_ctor_get(v_r_149_, 1);
v_v_311_ = lean_ctor_get(v_r_149_, 2);
v_isSharedCheck_322_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_322_ == 0)
{
lean_object* v_unused_323_; lean_object* v_unused_324_; 
v_unused_323_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_323_);
v_unused_324_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_324_);
v___x_313_ = v_r_149_;
v_isShared_314_ = v_isSharedCheck_322_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_v_311_);
lean_inc(v_k_310_);
lean_inc(v_size_309_);
lean_dec(v_r_149_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_322_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_316_; 
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 3, v_r_292_);
v___x_316_ = v___x_313_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_size_309_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_k_310_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_v_311_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v_r_292_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v_r_292_);
v___x_316_ = v_reuseFailAlloc_321_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = lean_unsigned_to_nat(2u);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v___x_316_);
lean_ctor_set(v___x_151_, 3, v_r_292_);
lean_ctor_set(v___x_151_, 0, v___x_317_);
v___x_319_ = v___x_151_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_320_, 3, v_r_292_);
lean_ctor_set(v_reuseFailAlloc_320_, 4, v___x_316_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
}
}
}
else
{
lean_object* v___x_326_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 3, v_r_149_);
lean_ctor_set(v___x_151_, 0, v___x_155_);
v___x_326_ = v___x_151_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_327_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_327_, 3, v_r_149_);
lean_ctor_set(v_reuseFailAlloc_327_, 4, v_r_149_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
return v___x_326_;
}
}
}
}
case 1:
{
lean_del_object(v___x_151_);
lean_dec(v_v_147_);
lean_dec(v_k_146_);
if (lean_obj_tag(v_l_148_) == 0)
{
if (lean_obj_tag(v_r_149_) == 0)
{
lean_object* v_size_328_; lean_object* v_k_329_; lean_object* v_v_330_; lean_object* v_l_331_; lean_object* v_r_332_; lean_object* v_size_333_; lean_object* v_k_334_; lean_object* v_v_335_; lean_object* v_l_336_; lean_object* v_r_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v_size_328_ = lean_ctor_get(v_l_148_, 0);
v_k_329_ = lean_ctor_get(v_l_148_, 1);
v_v_330_ = lean_ctor_get(v_l_148_, 2);
v_l_331_ = lean_ctor_get(v_l_148_, 3);
v_r_332_ = lean_ctor_get(v_l_148_, 4);
lean_inc(v_r_332_);
v_size_333_ = lean_ctor_get(v_r_149_, 0);
v_k_334_ = lean_ctor_get(v_r_149_, 1);
v_v_335_ = lean_ctor_get(v_r_149_, 2);
v_l_336_ = lean_ctor_get(v_r_149_, 3);
lean_inc(v_l_336_);
v_r_337_ = lean_ctor_get(v_r_149_, 4);
v___x_338_ = lean_unsigned_to_nat(1u);
v___x_339_ = lean_nat_dec_lt(v_size_328_, v_size_333_);
if (v___x_339_ == 0)
{
lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_475_; 
lean_inc(v_l_331_);
lean_inc(v_v_330_);
lean_inc(v_k_329_);
v_isSharedCheck_475_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_475_ == 0)
{
lean_object* v_unused_476_; lean_object* v_unused_477_; lean_object* v_unused_478_; lean_object* v_unused_479_; lean_object* v_unused_480_; 
v_unused_476_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_476_);
v_unused_477_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_477_);
v_unused_478_ = lean_ctor_get(v_l_148_, 2);
lean_dec(v_unused_478_);
v_unused_479_ = lean_ctor_get(v_l_148_, 1);
lean_dec(v_unused_479_);
v_unused_480_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_480_);
v___x_341_ = v_l_148_;
v_isShared_342_ = v_isSharedCheck_475_;
goto v_resetjp_340_;
}
else
{
lean_dec(v_l_148_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_475_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_343_; lean_object* v_tree_344_; 
v___x_343_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_329_, v_v_330_, v_l_331_, v_r_332_);
v_tree_344_ = lean_ctor_get(v___x_343_, 2);
if (lean_obj_tag(v_tree_344_) == 0)
{
lean_object* v_k_345_; lean_object* v_v_346_; lean_object* v_size_347_; lean_object* v___x_348_; lean_object* v___x_349_; uint8_t v___x_350_; 
lean_inc_ref(v_tree_344_);
v_k_345_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_k_345_);
v_v_346_ = lean_ctor_get(v___x_343_, 1);
lean_inc(v_v_346_);
lean_dec_ref(v___x_343_);
v_size_347_ = lean_ctor_get(v_tree_344_, 0);
v___x_348_ = lean_unsigned_to_nat(3u);
v___x_349_ = lean_nat_mul(v___x_348_, v_size_347_);
v___x_350_ = lean_nat_dec_lt(v___x_349_, v_size_333_);
lean_dec(v___x_349_);
if (v___x_350_ == 0)
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_354_; 
lean_dec(v_l_336_);
v___x_351_ = lean_nat_add(v___x_338_, v_size_347_);
v___x_352_ = lean_nat_add(v___x_351_, v_size_333_);
lean_dec(v___x_351_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v_r_149_);
lean_ctor_set(v___x_341_, 3, v_tree_344_);
lean_ctor_set(v___x_341_, 2, v_v_346_);
lean_ctor_set(v___x_341_, 1, v_k_345_);
lean_ctor_set(v___x_341_, 0, v___x_352_);
v___x_354_ = v___x_341_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_k_345_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_v_346_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v_tree_344_);
lean_ctor_set(v_reuseFailAlloc_355_, 4, v_r_149_);
v___x_354_ = v_reuseFailAlloc_355_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
return v___x_354_;
}
}
else
{
lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_410_; 
lean_inc(v_r_337_);
lean_inc(v_v_335_);
lean_inc(v_k_334_);
lean_inc(v_size_333_);
v_isSharedCheck_410_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_410_ == 0)
{
lean_object* v_unused_411_; lean_object* v_unused_412_; lean_object* v_unused_413_; lean_object* v_unused_414_; lean_object* v_unused_415_; 
v_unused_411_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_411_);
v_unused_412_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_r_149_, 2);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_r_149_, 1);
lean_dec(v_unused_414_);
v_unused_415_ = lean_ctor_get(v_r_149_, 0);
lean_dec(v_unused_415_);
v___x_357_ = v_r_149_;
v_isShared_358_ = v_isSharedCheck_410_;
goto v_resetjp_356_;
}
else
{
lean_dec(v_r_149_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_410_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v_size_359_; lean_object* v_k_360_; lean_object* v_v_361_; lean_object* v_l_362_; lean_object* v_r_363_; lean_object* v_size_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v_size_359_ = lean_ctor_get(v_l_336_, 0);
v_k_360_ = lean_ctor_get(v_l_336_, 1);
v_v_361_ = lean_ctor_get(v_l_336_, 2);
v_l_362_ = lean_ctor_get(v_l_336_, 3);
v_r_363_ = lean_ctor_get(v_l_336_, 4);
v_size_364_ = lean_ctor_get(v_r_337_, 0);
v___x_365_ = lean_unsigned_to_nat(2u);
v___x_366_ = lean_nat_mul(v___x_365_, v_size_364_);
v___x_367_ = lean_nat_dec_lt(v_size_359_, v___x_366_);
lean_dec(v___x_366_);
if (v___x_367_ == 0)
{
lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_395_; 
lean_inc(v_r_363_);
lean_inc(v_l_362_);
lean_inc(v_v_361_);
lean_inc(v_k_360_);
v_isSharedCheck_395_ = !lean_is_exclusive(v_l_336_);
if (v_isSharedCheck_395_ == 0)
{
lean_object* v_unused_396_; lean_object* v_unused_397_; lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_396_ = lean_ctor_get(v_l_336_, 4);
lean_dec(v_unused_396_);
v_unused_397_ = lean_ctor_get(v_l_336_, 3);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v_l_336_, 2);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_l_336_, 1);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_l_336_, 0);
lean_dec(v_unused_400_);
v___x_369_ = v_l_336_;
v_isShared_370_ = v_isSharedCheck_395_;
goto v_resetjp_368_;
}
else
{
lean_dec(v_l_336_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_395_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___y_374_; lean_object* v___y_375_; lean_object* v___y_376_; lean_object* v___y_385_; 
v___x_371_ = lean_nat_add(v___x_338_, v_size_347_);
v___x_372_ = lean_nat_add(v___x_371_, v_size_333_);
lean_dec(v_size_333_);
if (lean_obj_tag(v_l_362_) == 0)
{
lean_object* v_size_393_; 
v_size_393_ = lean_ctor_get(v_l_362_, 0);
lean_inc(v_size_393_);
v___y_385_ = v_size_393_;
goto v___jp_384_;
}
else
{
lean_object* v___x_394_; 
v___x_394_ = lean_unsigned_to_nat(0u);
v___y_385_ = v___x_394_;
goto v___jp_384_;
}
v___jp_373_:
{
lean_object* v___x_377_; lean_object* v___x_379_; 
v___x_377_ = lean_nat_add(v___y_374_, v___y_376_);
lean_dec(v___y_376_);
lean_dec(v___y_374_);
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 4, v_r_337_);
lean_ctor_set(v___x_369_, 3, v_r_363_);
lean_ctor_set(v___x_369_, 2, v_v_335_);
lean_ctor_set(v___x_369_, 1, v_k_334_);
lean_ctor_set(v___x_369_, 0, v___x_377_);
v___x_379_ = v___x_369_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v___x_377_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_383_, 3, v_r_363_);
lean_ctor_set(v_reuseFailAlloc_383_, 4, v_r_337_);
v___x_379_ = v_reuseFailAlloc_383_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_381_; 
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 4, v___x_379_);
lean_ctor_set(v___x_357_, 3, v___y_375_);
lean_ctor_set(v___x_357_, 2, v_v_361_);
lean_ctor_set(v___x_357_, 1, v_k_360_);
lean_ctor_set(v___x_357_, 0, v___x_372_);
v___x_381_ = v___x_357_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_k_360_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_v_361_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v___y_375_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
v___jp_384_:
{
lean_object* v___x_386_; lean_object* v___x_388_; 
v___x_386_ = lean_nat_add(v___x_371_, v___y_385_);
lean_dec(v___y_385_);
lean_dec(v___x_371_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v_l_362_);
lean_ctor_set(v___x_341_, 3, v_tree_344_);
lean_ctor_set(v___x_341_, 2, v_v_346_);
lean_ctor_set(v___x_341_, 1, v_k_345_);
lean_ctor_set(v___x_341_, 0, v___x_386_);
v___x_388_ = v___x_341_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v_k_345_);
lean_ctor_set(v_reuseFailAlloc_392_, 2, v_v_346_);
lean_ctor_set(v_reuseFailAlloc_392_, 3, v_tree_344_);
lean_ctor_set(v_reuseFailAlloc_392_, 4, v_l_362_);
v___x_388_ = v_reuseFailAlloc_392_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_389_; 
v___x_389_ = lean_nat_add(v___x_338_, v_size_364_);
if (lean_obj_tag(v_r_363_) == 0)
{
lean_object* v_size_390_; 
v_size_390_ = lean_ctor_get(v_r_363_, 0);
lean_inc(v_size_390_);
v___y_374_ = v___x_389_;
v___y_375_ = v___x_388_;
v___y_376_ = v_size_390_;
goto v___jp_373_;
}
else
{
lean_object* v___x_391_; 
v___x_391_ = lean_unsigned_to_nat(0u);
v___y_374_ = v___x_389_;
v___y_375_ = v___x_388_;
v___y_376_ = v___x_391_;
goto v___jp_373_;
}
}
}
}
}
else
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_401_ = lean_nat_add(v___x_338_, v_size_347_);
v___x_402_ = lean_nat_add(v___x_401_, v_size_333_);
lean_dec(v_size_333_);
v___x_403_ = lean_nat_add(v___x_401_, v_size_359_);
lean_dec(v___x_401_);
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 4, v_l_336_);
lean_ctor_set(v___x_357_, 3, v_tree_344_);
lean_ctor_set(v___x_357_, 2, v_v_346_);
lean_ctor_set(v___x_357_, 1, v_k_345_);
lean_ctor_set(v___x_357_, 0, v___x_403_);
v___x_405_ = v___x_357_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_403_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_k_345_);
lean_ctor_set(v_reuseFailAlloc_409_, 2, v_v_346_);
lean_ctor_set(v_reuseFailAlloc_409_, 3, v_tree_344_);
lean_ctor_set(v_reuseFailAlloc_409_, 4, v_l_336_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_407_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v_r_337_);
lean_ctor_set(v___x_341_, 3, v___x_405_);
lean_ctor_set(v___x_341_, 2, v_v_335_);
lean_ctor_set(v___x_341_, 1, v_k_334_);
lean_ctor_set(v___x_341_, 0, v___x_402_);
v___x_407_ = v___x_341_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_408_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_408_, 3, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_408_, 4, v_r_337_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
}
}
}
else
{
lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_469_; 
lean_inc(v_r_337_);
lean_inc(v_v_335_);
lean_inc(v_k_334_);
lean_inc(v_size_333_);
v_isSharedCheck_469_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_469_ == 0)
{
lean_object* v_unused_470_; lean_object* v_unused_471_; lean_object* v_unused_472_; lean_object* v_unused_473_; lean_object* v_unused_474_; 
v_unused_470_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_471_);
v_unused_472_ = lean_ctor_get(v_r_149_, 2);
lean_dec(v_unused_472_);
v_unused_473_ = lean_ctor_get(v_r_149_, 1);
lean_dec(v_unused_473_);
v_unused_474_ = lean_ctor_get(v_r_149_, 0);
lean_dec(v_unused_474_);
v___x_417_ = v_r_149_;
v_isShared_418_ = v_isSharedCheck_469_;
goto v_resetjp_416_;
}
else
{
lean_dec(v_r_149_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_469_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
if (lean_obj_tag(v_l_336_) == 0)
{
if (lean_obj_tag(v_r_337_) == 0)
{
lean_object* v_k_419_; lean_object* v_v_420_; lean_object* v_size_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_425_; 
lean_inc(v_tree_344_);
v_k_419_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_k_419_);
v_v_420_ = lean_ctor_get(v___x_343_, 1);
lean_inc(v_v_420_);
lean_dec_ref(v___x_343_);
v_size_421_ = lean_ctor_get(v_l_336_, 0);
v___x_422_ = lean_nat_add(v___x_338_, v_size_333_);
lean_dec(v_size_333_);
v___x_423_ = lean_nat_add(v___x_338_, v_size_421_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 4, v_l_336_);
lean_ctor_set(v___x_417_, 3, v_tree_344_);
lean_ctor_set(v___x_417_, 2, v_v_420_);
lean_ctor_set(v___x_417_, 1, v_k_419_);
lean_ctor_set(v___x_417_, 0, v___x_423_);
v___x_425_ = v___x_417_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_k_419_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_v_420_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v_tree_344_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_l_336_);
v___x_425_ = v_reuseFailAlloc_429_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_427_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v_r_337_);
lean_ctor_set(v___x_341_, 3, v___x_425_);
lean_ctor_set(v___x_341_, 2, v_v_335_);
lean_ctor_set(v___x_341_, 1, v_k_334_);
lean_ctor_set(v___x_341_, 0, v___x_422_);
v___x_427_ = v___x_341_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_422_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_428_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_428_, 3, v___x_425_);
lean_ctor_set(v_reuseFailAlloc_428_, 4, v_r_337_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
}
else
{
lean_object* v_k_430_; lean_object* v_v_431_; lean_object* v_k_432_; lean_object* v_v_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_447_; 
lean_dec(v_size_333_);
v_k_430_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_k_430_);
v_v_431_ = lean_ctor_get(v___x_343_, 1);
lean_inc(v_v_431_);
lean_dec_ref(v___x_343_);
v_k_432_ = lean_ctor_get(v_l_336_, 1);
v_v_433_ = lean_ctor_get(v_l_336_, 2);
v_isSharedCheck_447_ = !lean_is_exclusive(v_l_336_);
if (v_isSharedCheck_447_ == 0)
{
lean_object* v_unused_448_; lean_object* v_unused_449_; lean_object* v_unused_450_; 
v_unused_448_ = lean_ctor_get(v_l_336_, 4);
lean_dec(v_unused_448_);
v_unused_449_ = lean_ctor_get(v_l_336_, 3);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_l_336_, 0);
lean_dec(v_unused_450_);
v___x_435_ = v_l_336_;
v_isShared_436_ = v_isSharedCheck_447_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_v_433_);
lean_inc(v_k_432_);
lean_dec(v_l_336_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_447_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_437_; lean_object* v___x_439_; 
v___x_437_ = lean_unsigned_to_nat(3u);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 4, v_r_337_);
lean_ctor_set(v___x_435_, 3, v_r_337_);
lean_ctor_set(v___x_435_, 2, v_v_431_);
lean_ctor_set(v___x_435_, 1, v_k_430_);
lean_ctor_set(v___x_435_, 0, v___x_338_);
v___x_439_ = v___x_435_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_k_430_);
lean_ctor_set(v_reuseFailAlloc_446_, 2, v_v_431_);
lean_ctor_set(v_reuseFailAlloc_446_, 3, v_r_337_);
lean_ctor_set(v_reuseFailAlloc_446_, 4, v_r_337_);
v___x_439_ = v_reuseFailAlloc_446_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_441_; 
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 3, v_r_337_);
lean_ctor_set(v___x_417_, 0, v___x_338_);
v___x_441_ = v___x_417_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_445_, 3, v_r_337_);
lean_ctor_set(v_reuseFailAlloc_445_, 4, v_r_337_);
v___x_441_ = v_reuseFailAlloc_445_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_443_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v___x_441_);
lean_ctor_set(v___x_341_, 3, v___x_439_);
lean_ctor_set(v___x_341_, 2, v_v_433_);
lean_ctor_set(v___x_341_, 1, v_k_432_);
lean_ctor_set(v___x_341_, 0, v___x_437_);
v___x_443_ = v___x_341_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_k_432_);
lean_ctor_set(v_reuseFailAlloc_444_, 2, v_v_433_);
lean_ctor_set(v_reuseFailAlloc_444_, 3, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_444_, 4, v___x_441_);
v___x_443_ = v_reuseFailAlloc_444_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
return v___x_443_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_337_) == 0)
{
lean_object* v_k_451_; lean_object* v_v_452_; lean_object* v___x_453_; lean_object* v___x_455_; 
lean_dec(v_size_333_);
v_k_451_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_k_451_);
v_v_452_ = lean_ctor_get(v___x_343_, 1);
lean_inc(v_v_452_);
lean_dec_ref(v___x_343_);
v___x_453_ = lean_unsigned_to_nat(3u);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 4, v_l_336_);
lean_ctor_set(v___x_417_, 2, v_v_452_);
lean_ctor_set(v___x_417_, 1, v_k_451_);
lean_ctor_set(v___x_417_, 0, v___x_338_);
v___x_455_ = v___x_417_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_k_451_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v_v_452_);
lean_ctor_set(v_reuseFailAlloc_459_, 3, v_l_336_);
lean_ctor_set(v_reuseFailAlloc_459_, 4, v_l_336_);
v___x_455_ = v_reuseFailAlloc_459_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
lean_object* v___x_457_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v_r_337_);
lean_ctor_set(v___x_341_, 3, v___x_455_);
lean_ctor_set(v___x_341_, 2, v_v_335_);
lean_ctor_set(v___x_341_, 1, v_k_334_);
lean_ctor_set(v___x_341_, 0, v___x_453_);
v___x_457_ = v___x_341_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_453_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_458_, 3, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_458_, 4, v_r_337_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
else
{
lean_object* v_k_460_; lean_object* v_v_461_; lean_object* v___x_463_; 
v_k_460_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_k_460_);
v_v_461_ = lean_ctor_get(v___x_343_, 1);
lean_inc(v_v_461_);
lean_dec_ref(v___x_343_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 3, v_r_337_);
v___x_463_ = v___x_417_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_size_333_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_468_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_468_, 3, v_r_337_);
lean_ctor_set(v_reuseFailAlloc_468_, 4, v_r_337_);
v___x_463_ = v_reuseFailAlloc_468_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_464_ = lean_unsigned_to_nat(2u);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v___x_463_);
lean_ctor_set(v___x_341_, 3, v_r_337_);
lean_ctor_set(v___x_341_, 2, v_v_461_);
lean_ctor_set(v___x_341_, 1, v_k_460_);
lean_ctor_set(v___x_341_, 0, v___x_464_);
v___x_466_ = v___x_341_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_k_460_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_v_461_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v_r_337_);
lean_ctor_set(v_reuseFailAlloc_467_, 4, v___x_463_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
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
lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_633_; 
lean_inc(v_r_337_);
lean_inc(v_v_335_);
lean_inc(v_k_334_);
v_isSharedCheck_633_ = !lean_is_exclusive(v_r_149_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; lean_object* v_unused_637_; lean_object* v_unused_638_; 
v_unused_634_ = lean_ctor_get(v_r_149_, 4);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_r_149_, 3);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_r_149_, 2);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_r_149_, 1);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_r_149_, 0);
lean_dec(v_unused_638_);
v___x_482_ = v_r_149_;
v_isShared_483_ = v_isSharedCheck_633_;
goto v_resetjp_481_;
}
else
{
lean_dec(v_r_149_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_633_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v_tree_485_; 
v___x_484_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_334_, v_v_335_, v_l_336_, v_r_337_);
v_tree_485_ = lean_ctor_get(v___x_484_, 2);
lean_inc(v_tree_485_);
if (lean_obj_tag(v_tree_485_) == 0)
{
lean_object* v_k_486_; lean_object* v_v_487_; lean_object* v_size_488_; lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_k_486_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_k_486_);
v_v_487_ = lean_ctor_get(v___x_484_, 1);
lean_inc(v_v_487_);
lean_dec_ref(v___x_484_);
v_size_488_ = lean_ctor_get(v_tree_485_, 0);
v___x_489_ = lean_unsigned_to_nat(3u);
v___x_490_ = lean_nat_mul(v___x_489_, v_size_488_);
v___x_491_ = lean_nat_dec_lt(v___x_490_, v_size_328_);
lean_dec(v___x_490_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_495_; 
lean_dec(v_r_332_);
v___x_492_ = lean_nat_add(v___x_338_, v_size_328_);
v___x_493_ = lean_nat_add(v___x_492_, v_size_488_);
lean_dec(v___x_492_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_tree_485_);
lean_ctor_set(v___x_482_, 3, v_l_148_);
lean_ctor_set(v___x_482_, 2, v_v_487_);
lean_ctor_set(v___x_482_, 1, v_k_486_);
lean_ctor_set(v___x_482_, 0, v___x_493_);
v___x_495_ = v___x_482_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v___x_493_);
lean_ctor_set(v_reuseFailAlloc_496_, 1, v_k_486_);
lean_ctor_set(v_reuseFailAlloc_496_, 2, v_v_487_);
lean_ctor_set(v_reuseFailAlloc_496_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_496_, 4, v_tree_485_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
else
{
lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_562_; 
lean_inc(v_l_331_);
lean_inc(v_v_330_);
lean_inc(v_k_329_);
lean_inc(v_size_328_);
v_isSharedCheck_562_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; lean_object* v_unused_564_; lean_object* v_unused_565_; lean_object* v_unused_566_; lean_object* v_unused_567_; 
v_unused_563_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v_l_148_, 2);
lean_dec(v_unused_565_);
v_unused_566_ = lean_ctor_get(v_l_148_, 1);
lean_dec(v_unused_566_);
v_unused_567_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_567_);
v___x_498_ = v_l_148_;
v_isShared_499_ = v_isSharedCheck_562_;
goto v_resetjp_497_;
}
else
{
lean_dec(v_l_148_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_562_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v_size_500_; lean_object* v_size_501_; lean_object* v_k_502_; lean_object* v_v_503_; lean_object* v_l_504_; lean_object* v_r_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v_size_500_ = lean_ctor_get(v_l_331_, 0);
v_size_501_ = lean_ctor_get(v_r_332_, 0);
v_k_502_ = lean_ctor_get(v_r_332_, 1);
v_v_503_ = lean_ctor_get(v_r_332_, 2);
v_l_504_ = lean_ctor_get(v_r_332_, 3);
v_r_505_ = lean_ctor_get(v_r_332_, 4);
v___x_506_ = lean_unsigned_to_nat(2u);
v___x_507_ = lean_nat_mul(v___x_506_, v_size_500_);
v___x_508_ = lean_nat_dec_lt(v_size_501_, v___x_507_);
lean_dec(v___x_507_);
if (v___x_508_ == 0)
{
lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_546_; 
lean_inc(v_r_505_);
lean_inc(v_l_504_);
lean_inc(v_v_503_);
lean_inc(v_k_502_);
lean_del_object(v___x_498_);
v_isSharedCheck_546_ = !lean_is_exclusive(v_r_332_);
if (v_isSharedCheck_546_ == 0)
{
lean_object* v_unused_547_; lean_object* v_unused_548_; lean_object* v_unused_549_; lean_object* v_unused_550_; lean_object* v_unused_551_; 
v_unused_547_ = lean_ctor_get(v_r_332_, 4);
lean_dec(v_unused_547_);
v_unused_548_ = lean_ctor_get(v_r_332_, 3);
lean_dec(v_unused_548_);
v_unused_549_ = lean_ctor_get(v_r_332_, 2);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_r_332_, 1);
lean_dec(v_unused_550_);
v_unused_551_ = lean_ctor_get(v_r_332_, 0);
lean_dec(v_unused_551_);
v___x_510_ = v_r_332_;
v_isShared_511_ = v_isSharedCheck_546_;
goto v_resetjp_509_;
}
else
{
lean_dec(v_r_332_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_546_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___y_515_; lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___x_534_; lean_object* v___y_536_; 
v___x_512_ = lean_nat_add(v___x_338_, v_size_328_);
lean_dec(v_size_328_);
v___x_513_ = lean_nat_add(v___x_512_, v_size_488_);
lean_dec(v___x_512_);
v___x_534_ = lean_nat_add(v___x_338_, v_size_500_);
if (lean_obj_tag(v_l_504_) == 0)
{
lean_object* v_size_544_; 
v_size_544_ = lean_ctor_get(v_l_504_, 0);
lean_inc(v_size_544_);
v___y_536_ = v_size_544_;
goto v___jp_535_;
}
else
{
lean_object* v___x_545_; 
v___x_545_ = lean_unsigned_to_nat(0u);
v___y_536_ = v___x_545_;
goto v___jp_535_;
}
v___jp_514_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_nat_add(v___y_516_, v___y_517_);
lean_dec(v___y_517_);
lean_dec(v___y_516_);
lean_inc_ref(v_tree_485_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 4, v_tree_485_);
lean_ctor_set(v___x_510_, 3, v_r_505_);
lean_ctor_set(v___x_510_, 2, v_v_487_);
lean_ctor_set(v___x_510_, 1, v_k_486_);
lean_ctor_set(v___x_510_, 0, v___x_518_);
v___x_520_ = v___x_510_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_k_486_);
lean_ctor_set(v_reuseFailAlloc_533_, 2, v_v_487_);
lean_ctor_set(v_reuseFailAlloc_533_, 3, v_r_505_);
lean_ctor_set(v_reuseFailAlloc_533_, 4, v_tree_485_);
v___x_520_ = v_reuseFailAlloc_533_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_527_; 
v_isSharedCheck_527_ = !lean_is_exclusive(v_tree_485_);
if (v_isSharedCheck_527_ == 0)
{
lean_object* v_unused_528_; lean_object* v_unused_529_; lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; 
v_unused_528_ = lean_ctor_get(v_tree_485_, 4);
lean_dec(v_unused_528_);
v_unused_529_ = lean_ctor_get(v_tree_485_, 3);
lean_dec(v_unused_529_);
v_unused_530_ = lean_ctor_get(v_tree_485_, 2);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_tree_485_, 1);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_tree_485_, 0);
lean_dec(v_unused_532_);
v___x_522_ = v_tree_485_;
v_isShared_523_ = v_isSharedCheck_527_;
goto v_resetjp_521_;
}
else
{
lean_dec(v_tree_485_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_527_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
lean_object* v___x_525_; 
if (v_isShared_523_ == 0)
{
lean_ctor_set(v___x_522_, 4, v___x_520_);
lean_ctor_set(v___x_522_, 3, v___y_515_);
lean_ctor_set(v___x_522_, 2, v_v_503_);
lean_ctor_set(v___x_522_, 1, v_k_502_);
lean_ctor_set(v___x_522_, 0, v___x_513_);
v___x_525_ = v___x_522_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_k_502_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_v_503_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v___y_515_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v___x_520_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
return v___x_525_;
}
}
}
}
v___jp_535_:
{
lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_537_ = lean_nat_add(v___x_534_, v___y_536_);
lean_dec(v___y_536_);
lean_dec(v___x_534_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_l_504_);
lean_ctor_set(v___x_482_, 3, v_l_331_);
lean_ctor_set(v___x_482_, 2, v_v_330_);
lean_ctor_set(v___x_482_, 1, v_k_329_);
lean_ctor_set(v___x_482_, 0, v___x_537_);
v___x_539_ = v___x_482_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_537_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_k_329_);
lean_ctor_set(v_reuseFailAlloc_543_, 2, v_v_330_);
lean_ctor_set(v_reuseFailAlloc_543_, 3, v_l_331_);
lean_ctor_set(v_reuseFailAlloc_543_, 4, v_l_504_);
v___x_539_ = v_reuseFailAlloc_543_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
lean_object* v___x_540_; 
v___x_540_ = lean_nat_add(v___x_338_, v_size_488_);
if (lean_obj_tag(v_r_505_) == 0)
{
lean_object* v_size_541_; 
v_size_541_ = lean_ctor_get(v_r_505_, 0);
lean_inc(v_size_541_);
v___y_515_ = v___x_539_;
v___y_516_ = v___x_540_;
v___y_517_ = v_size_541_;
goto v___jp_514_;
}
else
{
lean_object* v___x_542_; 
v___x_542_ = lean_unsigned_to_nat(0u);
v___y_515_ = v___x_539_;
v___y_516_ = v___x_540_;
v___y_517_ = v___x_542_;
goto v___jp_514_;
}
}
}
}
}
else
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_552_ = lean_nat_add(v___x_338_, v_size_328_);
lean_dec(v_size_328_);
v___x_553_ = lean_nat_add(v___x_552_, v_size_488_);
lean_dec(v___x_552_);
v___x_554_ = lean_nat_add(v___x_338_, v_size_488_);
v___x_555_ = lean_nat_add(v___x_554_, v_size_501_);
lean_dec(v___x_554_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_tree_485_);
lean_ctor_set(v___x_482_, 3, v_r_332_);
lean_ctor_set(v___x_482_, 2, v_v_487_);
lean_ctor_set(v___x_482_, 1, v_k_486_);
lean_ctor_set(v___x_482_, 0, v___x_555_);
v___x_557_ = v___x_482_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_555_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_k_486_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_v_487_);
lean_ctor_set(v_reuseFailAlloc_561_, 3, v_r_332_);
lean_ctor_set(v_reuseFailAlloc_561_, 4, v_tree_485_);
v___x_557_ = v_reuseFailAlloc_561_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_559_; 
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 4, v___x_557_);
lean_ctor_set(v___x_498_, 0, v___x_553_);
v___x_559_ = v___x_498_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_553_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_k_329_);
lean_ctor_set(v_reuseFailAlloc_560_, 2, v_v_330_);
lean_ctor_set(v_reuseFailAlloc_560_, 3, v_l_331_);
lean_ctor_set(v_reuseFailAlloc_560_, 4, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_331_) == 0)
{
lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_591_; 
lean_inc_ref(v_l_331_);
lean_inc(v_v_330_);
lean_inc(v_k_329_);
lean_inc(v_size_328_);
v_isSharedCheck_591_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_591_ == 0)
{
lean_object* v_unused_592_; lean_object* v_unused_593_; lean_object* v_unused_594_; lean_object* v_unused_595_; lean_object* v_unused_596_; 
v_unused_592_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_592_);
v_unused_593_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_593_);
v_unused_594_ = lean_ctor_get(v_l_148_, 2);
lean_dec(v_unused_594_);
v_unused_595_ = lean_ctor_get(v_l_148_, 1);
lean_dec(v_unused_595_);
v_unused_596_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_596_);
v___x_569_ = v_l_148_;
v_isShared_570_ = v_isSharedCheck_591_;
goto v_resetjp_568_;
}
else
{
lean_dec(v_l_148_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_591_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
if (lean_obj_tag(v_r_332_) == 0)
{
lean_object* v_k_571_; lean_object* v_v_572_; lean_object* v_size_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_577_; 
v_k_571_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_k_571_);
v_v_572_ = lean_ctor_get(v___x_484_, 1);
lean_inc(v_v_572_);
lean_dec_ref(v___x_484_);
v_size_573_ = lean_ctor_get(v_r_332_, 0);
v___x_574_ = lean_nat_add(v___x_338_, v_size_328_);
lean_dec(v_size_328_);
v___x_575_ = lean_nat_add(v___x_338_, v_size_573_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_tree_485_);
lean_ctor_set(v___x_482_, 3, v_r_332_);
lean_ctor_set(v___x_482_, 2, v_v_572_);
lean_ctor_set(v___x_482_, 1, v_k_571_);
lean_ctor_set(v___x_482_, 0, v___x_575_);
v___x_577_ = v___x_482_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_575_);
lean_ctor_set(v_reuseFailAlloc_581_, 1, v_k_571_);
lean_ctor_set(v_reuseFailAlloc_581_, 2, v_v_572_);
lean_ctor_set(v_reuseFailAlloc_581_, 3, v_r_332_);
lean_ctor_set(v_reuseFailAlloc_581_, 4, v_tree_485_);
v___x_577_ = v_reuseFailAlloc_581_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_579_; 
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 4, v___x_577_);
lean_ctor_set(v___x_569_, 0, v___x_574_);
v___x_579_ = v___x_569_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v_k_329_);
lean_ctor_set(v_reuseFailAlloc_580_, 2, v_v_330_);
lean_ctor_set(v_reuseFailAlloc_580_, 3, v_l_331_);
lean_ctor_set(v_reuseFailAlloc_580_, 4, v___x_577_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
return v___x_579_;
}
}
}
else
{
lean_object* v_k_582_; lean_object* v_v_583_; lean_object* v___x_584_; lean_object* v___x_586_; 
lean_dec(v_size_328_);
v_k_582_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_k_582_);
v_v_583_ = lean_ctor_get(v___x_484_, 1);
lean_inc(v_v_583_);
lean_dec_ref(v___x_484_);
v___x_584_ = lean_unsigned_to_nat(3u);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_r_332_);
lean_ctor_set(v___x_482_, 3, v_r_332_);
lean_ctor_set(v___x_482_, 2, v_v_583_);
lean_ctor_set(v___x_482_, 1, v_k_582_);
lean_ctor_set(v___x_482_, 0, v___x_338_);
v___x_586_ = v___x_482_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_k_582_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v_v_583_);
lean_ctor_set(v_reuseFailAlloc_590_, 3, v_r_332_);
lean_ctor_set(v_reuseFailAlloc_590_, 4, v_r_332_);
v___x_586_ = v_reuseFailAlloc_590_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_588_; 
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 4, v___x_586_);
lean_ctor_set(v___x_569_, 0, v___x_584_);
v___x_588_ = v___x_569_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v___x_584_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_k_329_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v_v_330_);
lean_ctor_set(v_reuseFailAlloc_589_, 3, v_l_331_);
lean_ctor_set(v_reuseFailAlloc_589_, 4, v___x_586_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_332_) == 0)
{
lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_621_; 
lean_inc(v_l_331_);
lean_inc(v_v_330_);
lean_inc(v_k_329_);
v_isSharedCheck_621_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_621_ == 0)
{
lean_object* v_unused_622_; lean_object* v_unused_623_; lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; 
v_unused_622_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_622_);
v_unused_623_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_623_);
v_unused_624_ = lean_ctor_get(v_l_148_, 2);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_l_148_, 1);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_626_);
v___x_598_ = v_l_148_;
v_isShared_599_ = v_isSharedCheck_621_;
goto v_resetjp_597_;
}
else
{
lean_dec(v_l_148_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_621_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v_k_600_; lean_object* v_v_601_; lean_object* v_k_602_; lean_object* v_v_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_617_; 
v_k_600_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_k_600_);
v_v_601_ = lean_ctor_get(v___x_484_, 1);
lean_inc(v_v_601_);
lean_dec_ref(v___x_484_);
v_k_602_ = lean_ctor_get(v_r_332_, 1);
v_v_603_ = lean_ctor_get(v_r_332_, 2);
v_isSharedCheck_617_ = !lean_is_exclusive(v_r_332_);
if (v_isSharedCheck_617_ == 0)
{
lean_object* v_unused_618_; lean_object* v_unused_619_; lean_object* v_unused_620_; 
v_unused_618_ = lean_ctor_get(v_r_332_, 4);
lean_dec(v_unused_618_);
v_unused_619_ = lean_ctor_get(v_r_332_, 3);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v_r_332_, 0);
lean_dec(v_unused_620_);
v___x_605_ = v_r_332_;
v_isShared_606_ = v_isSharedCheck_617_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_v_603_);
lean_inc(v_k_602_);
lean_dec(v_r_332_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_617_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_607_ = lean_unsigned_to_nat(3u);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 4, v_l_331_);
lean_ctor_set(v___x_605_, 3, v_l_331_);
lean_ctor_set(v___x_605_, 2, v_v_330_);
lean_ctor_set(v___x_605_, 1, v_k_329_);
lean_ctor_set(v___x_605_, 0, v___x_338_);
v___x_609_ = v___x_605_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_k_329_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_v_330_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v_l_331_);
lean_ctor_set(v_reuseFailAlloc_616_, 4, v_l_331_);
v___x_609_ = v_reuseFailAlloc_616_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
lean_object* v___x_611_; 
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_l_331_);
lean_ctor_set(v___x_482_, 3, v_l_331_);
lean_ctor_set(v___x_482_, 2, v_v_601_);
lean_ctor_set(v___x_482_, 1, v_k_600_);
lean_ctor_set(v___x_482_, 0, v___x_338_);
v___x_611_ = v___x_482_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_615_, 1, v_k_600_);
lean_ctor_set(v_reuseFailAlloc_615_, 2, v_v_601_);
lean_ctor_set(v_reuseFailAlloc_615_, 3, v_l_331_);
lean_ctor_set(v_reuseFailAlloc_615_, 4, v_l_331_);
v___x_611_ = v_reuseFailAlloc_615_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_613_; 
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 4, v___x_611_);
lean_ctor_set(v___x_598_, 3, v___x_609_);
lean_ctor_set(v___x_598_, 2, v_v_603_);
lean_ctor_set(v___x_598_, 1, v_k_602_);
lean_ctor_set(v___x_598_, 0, v___x_607_);
v___x_613_ = v___x_598_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_k_602_);
lean_ctor_set(v_reuseFailAlloc_614_, 2, v_v_603_);
lean_ctor_set(v_reuseFailAlloc_614_, 3, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_614_, 4, v___x_611_);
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
}
}
else
{
lean_object* v_k_627_; lean_object* v_v_628_; lean_object* v___x_629_; lean_object* v___x_631_; 
v_k_627_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_k_627_);
v_v_628_ = lean_ctor_get(v___x_484_, 1);
lean_inc(v_v_628_);
lean_dec_ref(v___x_484_);
v___x_629_ = lean_unsigned_to_nat(2u);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_r_332_);
lean_ctor_set(v___x_482_, 3, v_l_148_);
lean_ctor_set(v___x_482_, 2, v_v_628_);
lean_ctor_set(v___x_482_, 1, v_k_627_);
lean_ctor_set(v___x_482_, 0, v___x_629_);
v___x_631_ = v___x_482_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_629_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_r_332_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
}
}
}
else
{
return v_l_148_;
}
}
else
{
return v_r_149_;
}
}
default: 
{
lean_object* v_impl_639_; lean_object* v___x_640_; 
v_impl_639_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_144_, v_r_149_);
v___x_640_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_639_) == 0)
{
if (lean_obj_tag(v_l_148_) == 0)
{
lean_object* v_size_641_; lean_object* v_size_642_; lean_object* v_k_643_; lean_object* v_v_644_; lean_object* v_l_645_; lean_object* v_r_646_; lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v_size_641_ = lean_ctor_get(v_impl_639_, 0);
v_size_642_ = lean_ctor_get(v_l_148_, 0);
v_k_643_ = lean_ctor_get(v_l_148_, 1);
v_v_644_ = lean_ctor_get(v_l_148_, 2);
v_l_645_ = lean_ctor_get(v_l_148_, 3);
v_r_646_ = lean_ctor_get(v_l_148_, 4);
lean_inc(v_r_646_);
v___x_647_ = lean_unsigned_to_nat(3u);
v___x_648_ = lean_nat_mul(v___x_647_, v_size_641_);
v___x_649_ = lean_nat_dec_lt(v___x_648_, v_size_642_);
lean_dec(v___x_648_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_653_; 
lean_dec(v_r_646_);
v___x_650_ = lean_nat_add(v___x_640_, v_size_642_);
v___x_651_ = lean_nat_add(v___x_650_, v_size_641_);
lean_dec(v___x_650_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_impl_639_);
lean_ctor_set(v___x_151_, 0, v___x_651_);
v___x_653_ = v___x_151_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___x_651_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_654_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_654_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_654_, 4, v_impl_639_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
else
{
lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_720_; 
lean_inc(v_l_645_);
lean_inc(v_v_644_);
lean_inc(v_k_643_);
lean_inc(v_size_642_);
v_isSharedCheck_720_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_720_ == 0)
{
lean_object* v_unused_721_; lean_object* v_unused_722_; lean_object* v_unused_723_; lean_object* v_unused_724_; lean_object* v_unused_725_; 
v_unused_721_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_721_);
v_unused_722_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_722_);
v_unused_723_ = lean_ctor_get(v_l_148_, 2);
lean_dec(v_unused_723_);
v_unused_724_ = lean_ctor_get(v_l_148_, 1);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_725_);
v___x_656_ = v_l_148_;
v_isShared_657_ = v_isSharedCheck_720_;
goto v_resetjp_655_;
}
else
{
lean_dec(v_l_148_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_720_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v_size_658_; lean_object* v_size_659_; lean_object* v_k_660_; lean_object* v_v_661_; lean_object* v_l_662_; lean_object* v_r_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v_size_658_ = lean_ctor_get(v_l_645_, 0);
v_size_659_ = lean_ctor_get(v_r_646_, 0);
v_k_660_ = lean_ctor_get(v_r_646_, 1);
v_v_661_ = lean_ctor_get(v_r_646_, 2);
v_l_662_ = lean_ctor_get(v_r_646_, 3);
v_r_663_ = lean_ctor_get(v_r_646_, 4);
v___x_664_ = lean_unsigned_to_nat(2u);
v___x_665_ = lean_nat_mul(v___x_664_, v_size_658_);
v___x_666_ = lean_nat_dec_lt(v_size_659_, v___x_665_);
lean_dec(v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_695_; 
lean_inc(v_r_663_);
lean_inc(v_l_662_);
lean_inc(v_v_661_);
lean_inc(v_k_660_);
v_isSharedCheck_695_ = !lean_is_exclusive(v_r_646_);
if (v_isSharedCheck_695_ == 0)
{
lean_object* v_unused_696_; lean_object* v_unused_697_; lean_object* v_unused_698_; lean_object* v_unused_699_; lean_object* v_unused_700_; 
v_unused_696_ = lean_ctor_get(v_r_646_, 4);
lean_dec(v_unused_696_);
v_unused_697_ = lean_ctor_get(v_r_646_, 3);
lean_dec(v_unused_697_);
v_unused_698_ = lean_ctor_get(v_r_646_, 2);
lean_dec(v_unused_698_);
v_unused_699_ = lean_ctor_get(v_r_646_, 1);
lean_dec(v_unused_699_);
v_unused_700_ = lean_ctor_get(v_r_646_, 0);
lean_dec(v_unused_700_);
v___x_668_ = v_r_646_;
v_isShared_669_ = v_isSharedCheck_695_;
goto v_resetjp_667_;
}
else
{
lean_dec(v_r_646_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_695_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___x_683_; lean_object* v___y_685_; 
v___x_670_ = lean_nat_add(v___x_640_, v_size_642_);
lean_dec(v_size_642_);
v___x_671_ = lean_nat_add(v___x_670_, v_size_641_);
lean_dec(v___x_670_);
v___x_683_ = lean_nat_add(v___x_640_, v_size_658_);
if (lean_obj_tag(v_l_662_) == 0)
{
lean_object* v_size_693_; 
v_size_693_ = lean_ctor_get(v_l_662_, 0);
lean_inc(v_size_693_);
v___y_685_ = v_size_693_;
goto v___jp_684_;
}
else
{
lean_object* v___x_694_; 
v___x_694_ = lean_unsigned_to_nat(0u);
v___y_685_ = v___x_694_;
goto v___jp_684_;
}
v___jp_672_:
{
lean_object* v___x_676_; lean_object* v___x_678_; 
v___x_676_ = lean_nat_add(v___y_673_, v___y_675_);
lean_dec(v___y_675_);
lean_dec(v___y_673_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 4, v_impl_639_);
lean_ctor_set(v___x_668_, 3, v_r_663_);
lean_ctor_set(v___x_668_, 2, v_v_147_);
lean_ctor_set(v___x_668_, 1, v_k_146_);
lean_ctor_set(v___x_668_, 0, v___x_676_);
v___x_678_ = v___x_668_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_676_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v_r_663_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v_impl_639_);
v___x_678_ = v_reuseFailAlloc_682_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
lean_object* v___x_680_; 
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 4, v___x_678_);
lean_ctor_set(v___x_656_, 3, v___y_674_);
lean_ctor_set(v___x_656_, 2, v_v_661_);
lean_ctor_set(v___x_656_, 1, v_k_660_);
lean_ctor_set(v___x_656_, 0, v___x_671_);
v___x_680_ = v___x_656_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_671_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_k_660_);
lean_ctor_set(v_reuseFailAlloc_681_, 2, v_v_661_);
lean_ctor_set(v_reuseFailAlloc_681_, 3, v___y_674_);
lean_ctor_set(v_reuseFailAlloc_681_, 4, v___x_678_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
v___jp_684_:
{
lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_686_ = lean_nat_add(v___x_683_, v___y_685_);
lean_dec(v___y_685_);
lean_dec(v___x_683_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_l_662_);
lean_ctor_set(v___x_151_, 3, v_l_645_);
lean_ctor_set(v___x_151_, 2, v_v_644_);
lean_ctor_set(v___x_151_, 1, v_k_643_);
lean_ctor_set(v___x_151_, 0, v___x_686_);
v___x_688_ = v___x_151_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_686_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_k_643_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_v_644_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_l_645_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_l_662_);
v___x_688_ = v_reuseFailAlloc_692_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_689_; 
v___x_689_ = lean_nat_add(v___x_640_, v_size_641_);
if (lean_obj_tag(v_r_663_) == 0)
{
lean_object* v_size_690_; 
v_size_690_ = lean_ctor_get(v_r_663_, 0);
lean_inc(v_size_690_);
v___y_673_ = v___x_689_;
v___y_674_ = v___x_688_;
v___y_675_ = v_size_690_;
goto v___jp_672_;
}
else
{
lean_object* v___x_691_; 
v___x_691_ = lean_unsigned_to_nat(0u);
v___y_673_ = v___x_689_;
v___y_674_ = v___x_688_;
v___y_675_ = v___x_691_;
goto v___jp_672_;
}
}
}
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_706_; 
lean_del_object(v___x_151_);
v___x_701_ = lean_nat_add(v___x_640_, v_size_642_);
lean_dec(v_size_642_);
v___x_702_ = lean_nat_add(v___x_701_, v_size_641_);
lean_dec(v___x_701_);
v___x_703_ = lean_nat_add(v___x_640_, v_size_641_);
v___x_704_ = lean_nat_add(v___x_703_, v_size_659_);
lean_dec(v___x_703_);
lean_inc_ref(v_impl_639_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 4, v_impl_639_);
lean_ctor_set(v___x_656_, 3, v_r_646_);
lean_ctor_set(v___x_656_, 2, v_v_147_);
lean_ctor_set(v___x_656_, 1, v_k_146_);
lean_ctor_set(v___x_656_, 0, v___x_704_);
v___x_706_ = v___x_656_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_704_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_719_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_719_, 3, v_r_646_);
lean_ctor_set(v_reuseFailAlloc_719_, 4, v_impl_639_);
v___x_706_ = v_reuseFailAlloc_719_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_713_; 
v_isSharedCheck_713_ = !lean_is_exclusive(v_impl_639_);
if (v_isSharedCheck_713_ == 0)
{
lean_object* v_unused_714_; lean_object* v_unused_715_; lean_object* v_unused_716_; lean_object* v_unused_717_; lean_object* v_unused_718_; 
v_unused_714_ = lean_ctor_get(v_impl_639_, 4);
lean_dec(v_unused_714_);
v_unused_715_ = lean_ctor_get(v_impl_639_, 3);
lean_dec(v_unused_715_);
v_unused_716_ = lean_ctor_get(v_impl_639_, 2);
lean_dec(v_unused_716_);
v_unused_717_ = lean_ctor_get(v_impl_639_, 1);
lean_dec(v_unused_717_);
v_unused_718_ = lean_ctor_get(v_impl_639_, 0);
lean_dec(v_unused_718_);
v___x_708_ = v_impl_639_;
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
else
{
lean_dec(v_impl_639_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 4, v___x_706_);
lean_ctor_set(v___x_708_, 3, v_l_645_);
lean_ctor_set(v___x_708_, 2, v_v_644_);
lean_ctor_set(v___x_708_, 1, v_k_643_);
lean_ctor_set(v___x_708_, 0, v___x_702_);
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_702_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_k_643_);
lean_ctor_set(v_reuseFailAlloc_712_, 2, v_v_644_);
lean_ctor_set(v_reuseFailAlloc_712_, 3, v_l_645_);
lean_ctor_set(v_reuseFailAlloc_712_, 4, v___x_706_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_726_; lean_object* v___x_727_; lean_object* v___x_729_; 
v_size_726_ = lean_ctor_get(v_impl_639_, 0);
v___x_727_ = lean_nat_add(v___x_640_, v_size_726_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_impl_639_);
lean_ctor_set(v___x_151_, 0, v___x_727_);
v___x_729_ = v___x_151_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_730_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_730_, 4, v_impl_639_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
return v___x_729_;
}
}
}
else
{
if (lean_obj_tag(v_l_148_) == 0)
{
lean_object* v_l_731_; 
v_l_731_ = lean_ctor_get(v_l_148_, 3);
if (lean_obj_tag(v_l_731_) == 0)
{
lean_object* v_r_732_; 
lean_inc_ref(v_l_731_);
v_r_732_ = lean_ctor_get(v_l_148_, 4);
lean_inc(v_r_732_);
if (lean_obj_tag(v_r_732_) == 0)
{
lean_object* v_size_733_; lean_object* v_k_734_; lean_object* v_v_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_748_; 
v_size_733_ = lean_ctor_get(v_l_148_, 0);
v_k_734_ = lean_ctor_get(v_l_148_, 1);
v_v_735_ = lean_ctor_get(v_l_148_, 2);
v_isSharedCheck_748_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_748_ == 0)
{
lean_object* v_unused_749_; lean_object* v_unused_750_; 
v_unused_749_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_749_);
v_unused_750_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_750_);
v___x_737_ = v_l_148_;
v_isShared_738_ = v_isSharedCheck_748_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_v_735_);
lean_inc(v_k_734_);
lean_inc(v_size_733_);
lean_dec(v_l_148_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_748_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v_size_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_743_; 
v_size_739_ = lean_ctor_get(v_r_732_, 0);
v___x_740_ = lean_nat_add(v___x_640_, v_size_733_);
lean_dec(v_size_733_);
v___x_741_ = lean_nat_add(v___x_640_, v_size_739_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 4, v_impl_639_);
lean_ctor_set(v___x_737_, 3, v_r_732_);
lean_ctor_set(v___x_737_, 2, v_v_147_);
lean_ctor_set(v___x_737_, 1, v_k_146_);
lean_ctor_set(v___x_737_, 0, v___x_741_);
v___x_743_ = v___x_737_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_r_732_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v_impl_639_);
v___x_743_ = v_reuseFailAlloc_747_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
lean_object* v___x_745_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v___x_743_);
lean_ctor_set(v___x_151_, 3, v_l_731_);
lean_ctor_set(v___x_151_, 2, v_v_735_);
lean_ctor_set(v___x_151_, 1, v_k_734_);
lean_ctor_set(v___x_151_, 0, v___x_740_);
v___x_745_ = v___x_151_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v_k_734_);
lean_ctor_set(v_reuseFailAlloc_746_, 2, v_v_735_);
lean_ctor_set(v_reuseFailAlloc_746_, 3, v_l_731_);
lean_ctor_set(v_reuseFailAlloc_746_, 4, v___x_743_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
else
{
lean_object* v_k_751_; lean_object* v_v_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_763_; 
v_k_751_ = lean_ctor_get(v_l_148_, 1);
v_v_752_ = lean_ctor_get(v_l_148_, 2);
v_isSharedCheck_763_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; lean_object* v_unused_765_; lean_object* v_unused_766_; 
v_unused_764_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_764_);
v_unused_765_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_765_);
v_unused_766_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_766_);
v___x_754_ = v_l_148_;
v_isShared_755_ = v_isSharedCheck_763_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_v_752_);
lean_inc(v_k_751_);
lean_dec(v_l_148_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_763_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_756_; lean_object* v___x_758_; 
v___x_756_ = lean_unsigned_to_nat(3u);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 3, v_r_732_);
lean_ctor_set(v___x_754_, 2, v_v_147_);
lean_ctor_set(v___x_754_, 1, v_k_146_);
lean_ctor_set(v___x_754_, 0, v___x_640_);
v___x_758_ = v___x_754_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v_r_732_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v_r_732_);
v___x_758_ = v_reuseFailAlloc_762_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_760_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v___x_758_);
lean_ctor_set(v___x_151_, 3, v_l_731_);
lean_ctor_set(v___x_151_, 2, v_v_752_);
lean_ctor_set(v___x_151_, 1, v_k_751_);
lean_ctor_set(v___x_151_, 0, v___x_756_);
v___x_760_ = v___x_151_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_k_751_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_v_752_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v_l_731_);
lean_ctor_set(v_reuseFailAlloc_761_, 4, v___x_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
}
else
{
lean_object* v_r_767_; 
v_r_767_ = lean_ctor_get(v_l_148_, 4);
lean_inc(v_r_767_);
if (lean_obj_tag(v_r_767_) == 0)
{
lean_object* v_k_768_; lean_object* v_v_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_792_; 
lean_inc(v_l_731_);
v_k_768_ = lean_ctor_get(v_l_148_, 1);
v_v_769_ = lean_ctor_get(v_l_148_, 2);
v_isSharedCheck_792_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_792_ == 0)
{
lean_object* v_unused_793_; lean_object* v_unused_794_; lean_object* v_unused_795_; 
v_unused_793_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_793_);
v_unused_794_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_794_);
v_unused_795_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_795_);
v___x_771_ = v_l_148_;
v_isShared_772_ = v_isSharedCheck_792_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_v_769_);
lean_inc(v_k_768_);
lean_dec(v_l_148_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_792_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v_k_773_; lean_object* v_v_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_788_; 
v_k_773_ = lean_ctor_get(v_r_767_, 1);
v_v_774_ = lean_ctor_get(v_r_767_, 2);
v_isSharedCheck_788_ = !lean_is_exclusive(v_r_767_);
if (v_isSharedCheck_788_ == 0)
{
lean_object* v_unused_789_; lean_object* v_unused_790_; lean_object* v_unused_791_; 
v_unused_789_ = lean_ctor_get(v_r_767_, 4);
lean_dec(v_unused_789_);
v_unused_790_ = lean_ctor_get(v_r_767_, 3);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_r_767_, 0);
lean_dec(v_unused_791_);
v___x_776_ = v_r_767_;
v_isShared_777_ = v_isSharedCheck_788_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_v_774_);
lean_inc(v_k_773_);
lean_dec(v_r_767_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_788_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_778_ = lean_unsigned_to_nat(3u);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 4, v_l_731_);
lean_ctor_set(v___x_776_, 3, v_l_731_);
lean_ctor_set(v___x_776_, 2, v_v_769_);
lean_ctor_set(v___x_776_, 1, v_k_768_);
lean_ctor_set(v___x_776_, 0, v___x_640_);
v___x_780_ = v___x_776_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v_k_768_);
lean_ctor_set(v_reuseFailAlloc_787_, 2, v_v_769_);
lean_ctor_set(v_reuseFailAlloc_787_, 3, v_l_731_);
lean_ctor_set(v_reuseFailAlloc_787_, 4, v_l_731_);
v___x_780_ = v_reuseFailAlloc_787_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_782_; 
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 4, v_l_731_);
lean_ctor_set(v___x_771_, 2, v_v_147_);
lean_ctor_set(v___x_771_, 1, v_k_146_);
lean_ctor_set(v___x_771_, 0, v___x_640_);
v___x_782_ = v___x_771_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_786_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_786_, 3, v_l_731_);
lean_ctor_set(v_reuseFailAlloc_786_, 4, v_l_731_);
v___x_782_ = v_reuseFailAlloc_786_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
lean_object* v___x_784_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v___x_782_);
lean_ctor_set(v___x_151_, 3, v___x_780_);
lean_ctor_set(v___x_151_, 2, v_v_774_);
lean_ctor_set(v___x_151_, 1, v_k_773_);
lean_ctor_set(v___x_151_, 0, v___x_778_);
v___x_784_ = v___x_151_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_k_773_);
lean_ctor_set(v_reuseFailAlloc_785_, 2, v_v_774_);
lean_ctor_set(v_reuseFailAlloc_785_, 3, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_785_, 4, v___x_782_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
}
}
}
else
{
lean_object* v___x_796_; lean_object* v___x_798_; 
v___x_796_ = lean_unsigned_to_nat(2u);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_r_767_);
lean_ctor_set(v___x_151_, 0, v___x_796_);
v___x_798_ = v___x_151_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v_r_767_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
else
{
lean_object* v___x_801_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 4, v_l_148_);
lean_ctor_set(v___x_151_, 0, v___x_640_);
v___x_801_ = v___x_151_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v_k_146_);
lean_ctor_set(v_reuseFailAlloc_802_, 2, v_v_147_);
lean_ctor_set(v_reuseFailAlloc_802_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_802_, 4, v_l_148_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
}
}
}
}
else
{
return v_t_145_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg___boxed(lean_object* v_k_805_, lean_object* v_t_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_805_, v_t_806_);
lean_dec(v_k_805_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement(lean_object* v_m_808_, lean_object* v_x_809_){
_start:
{
lean_object* v_snd_810_; 
v_snd_810_ = lean_ctor_get(v_x_809_, 1);
if (lean_obj_tag(v_snd_810_) == 0)
{
lean_object* v_fst_811_; lean_object* v___x_812_; 
v_fst_811_ = lean_ctor_get(v_x_809_, 0);
lean_inc(v_fst_811_);
lean_dec_ref(v_x_809_);
v___x_812_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_fst_811_, v_m_808_);
lean_dec(v_fst_811_);
return v___x_812_;
}
else
{
lean_object* v_fst_813_; lean_object* v_val_814_; lean_object* v___x_815_; 
lean_inc_ref(v_snd_810_);
v_fst_813_ = lean_ctor_get(v_x_809_, 0);
lean_inc(v_fst_813_);
lean_dec_ref(v_x_809_);
v_val_814_ = lean_ctor_get(v_snd_810_, 0);
lean_inc(v_val_814_);
lean_dec_ref_known(v_snd_810_, 1);
v___x_815_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_813_, v_val_814_, v_m_808_);
return v___x_815_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0(lean_object* v_00_u03b2_816_, lean_object* v_k_817_, lean_object* v_t_818_, lean_object* v_h_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_817_, v_t_818_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___boxed(lean_object* v_00_u03b2_821_, lean_object* v_k_822_, lean_object* v_t_823_, lean_object* v_h_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0(v_00_u03b2_821_, v_k_822_, v_t_823_, v_h_824_);
lean_dec(v_k_822_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_(lean_object* v_es_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = lean_array_mk(v_es_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_828_, size_t v_i_829_, size_t v_stop_830_, lean_object* v_b_831_){
_start:
{
uint8_t v___x_832_; 
v___x_832_ = lean_usize_dec_eq(v_i_829_, v_stop_830_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; lean_object* v___x_834_; size_t v___x_835_; size_t v___x_836_; 
v___x_833_ = lean_array_uget_borrowed(v_as_828_, v_i_829_);
lean_inc(v___x_833_);
v___x_834_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement(v_b_831_, v___x_833_);
v___x_835_ = ((size_t)1ULL);
v___x_836_ = lean_usize_add(v_i_829_, v___x_835_);
v_i_829_ = v___x_836_;
v_b_831_ = v___x_834_;
goto _start;
}
else
{
return v_b_831_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_838_, lean_object* v_i_839_, lean_object* v_stop_840_, lean_object* v_b_841_){
_start:
{
size_t v_i_boxed_842_; size_t v_stop_boxed_843_; lean_object* v_res_844_; 
v_i_boxed_842_ = lean_unbox_usize(v_i_839_);
lean_dec(v_i_839_);
v_stop_boxed_843_ = lean_unbox_usize(v_stop_840_);
lean_dec(v_stop_840_);
v_res_844_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(v_as_838_, v_i_boxed_842_, v_stop_boxed_843_, v_b_841_);
lean_dec_ref(v_as_838_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_845_, size_t v_i_846_, size_t v_stop_847_, lean_object* v_b_848_){
_start:
{
lean_object* v___y_850_; uint8_t v___x_854_; 
v___x_854_ = lean_usize_dec_eq(v_i_846_, v_stop_847_);
if (v___x_854_ == 0)
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; 
v___x_855_ = lean_array_uget_borrowed(v_as_845_, v_i_846_);
v___x_856_ = lean_unsigned_to_nat(0u);
v___x_857_ = lean_array_get_size(v___x_855_);
v___x_858_ = lean_nat_dec_lt(v___x_856_, v___x_857_);
if (v___x_858_ == 0)
{
v___y_850_ = v_b_848_;
goto v___jp_849_;
}
else
{
size_t v___x_859_; size_t v___x_860_; lean_object* v___x_861_; 
v___x_859_ = ((size_t)0ULL);
v___x_860_ = lean_usize_of_nat(v___x_857_);
v___x_861_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(v___x_855_, v___x_859_, v___x_860_, v_b_848_);
v___y_850_ = v___x_861_;
goto v___jp_849_;
}
}
else
{
return v_b_848_;
}
v___jp_849_:
{
size_t v___x_851_; size_t v___x_852_; 
v___x_851_ = ((size_t)1ULL);
v___x_852_ = lean_usize_add(v_i_846_, v___x_851_);
v_i_846_ = v___x_852_;
v_b_848_ = v___y_850_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_862_, lean_object* v_i_863_, lean_object* v_stop_864_, lean_object* v_b_865_){
_start:
{
size_t v_i_boxed_866_; size_t v_stop_boxed_867_; lean_object* v_res_868_; 
v_i_boxed_866_ = lean_unbox_usize(v_i_863_);
lean_dec(v_i_863_);
v_stop_boxed_867_ = lean_unbox_usize(v_stop_864_);
lean_dec(v_stop_864_);
v_res_868_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(v_as_862_, v_i_boxed_866_, v_stop_boxed_867_, v_b_865_);
lean_dec_ref(v_as_862_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0(lean_object* v_initState_869_, lean_object* v_as_870_){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_871_ = lean_unsigned_to_nat(0u);
v___x_872_ = lean_array_get_size(v_as_870_);
v___x_873_ = lean_nat_dec_lt(v___x_871_, v___x_872_);
if (v___x_873_ == 0)
{
return v_initState_869_;
}
else
{
size_t v___x_874_; size_t v___x_875_; lean_object* v___x_876_; 
v___x_874_ = ((size_t)0ULL);
v___x_875_ = lean_usize_of_nat(v___x_872_);
v___x_876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(v_as_870_, v___x_874_, v___x_875_, v_initState_869_);
return v___x_876_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_877_, lean_object* v_as_878_){
_start:
{
lean_object* v_res_879_; 
v_res_879_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0(v_initState_877_, v_as_878_);
lean_dec_ref(v_as_878_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_898_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_));
v___x_899_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2____boxed(lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_();
return v_res_901_;
}
}
static lean_object* _init_l_Lean_Elab_isDeprecatedSyntax___closed__0(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_box(1);
v___x_903_ = lean_thunk_pure(v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_Elab_isDeprecatedSyntax___closed__1(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_904_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__0, &l_Lean_Elab_isDeprecatedSyntax___closed__0_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__0);
v___x_905_ = lean_box(0);
v___x_906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
lean_ctor_set(v___x_906_, 1, v___x_904_);
return v___x_906_;
}
}
static lean_object* _init_l_Lean_Elab_isDeprecatedSyntax___closed__2(void){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_907_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__1, &l_Lean_Elab_isDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__1);
v___x_908_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_907_);
return v___x_908_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_isDeprecatedSyntax(lean_object* v_env_909_, lean_object* v_kind_910_){
_start:
{
lean_object* v___x_911_; lean_object* v_toEnvExtension_912_; lean_object* v_asyncMode_913_; lean_object* v___x_914_; uint8_t v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v_state_918_; lean_object* v_snd_919_; lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_911_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_912_ = lean_ctor_get(v___x_911_, 0);
v_asyncMode_913_ = lean_ctor_get(v_toEnvExtension_912_, 2);
v___x_914_ = lean_box(0);
v___x_915_ = 0;
v___x_916_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_917_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_916_, v_toEnvExtension_912_, v_env_909_, v_asyncMode_913_, v___x_914_, v___x_915_);
v_state_918_ = lean_ctor_get(v___x_917_, 1);
lean_inc(v_state_918_);
lean_dec(v___x_917_);
v_snd_919_ = lean_ctor_get(v_state_918_, 1);
lean_inc(v_snd_919_);
lean_dec(v_state_918_);
v___x_920_ = lean_thunk_get_own(v_snd_919_);
lean_dec(v_snd_919_);
v___x_921_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_kind_910_, v___x_920_);
lean_dec(v___x_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isDeprecatedSyntax___boxed(lean_object* v_env_922_, lean_object* v_kind_923_){
_start:
{
uint8_t v_res_924_; lean_object* v_r_925_; 
v_res_924_ = l_Lean_Elab_isDeprecatedSyntax(v_env_922_, v_kind_923_);
lean_dec(v_kind_923_);
lean_dec_ref(v_env_922_);
v_r_925_ = lean_box(v_res_924_);
return v_r_925_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_926_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
return v___x_928_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_929_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_930_ = lean_unsigned_to_nat(0u);
v___x_931_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
lean_ctor_set(v___x_931_, 2, v___x_930_);
lean_ctor_set(v___x_931_, 3, v___x_930_);
lean_ctor_set(v___x_931_, 4, v___x_929_);
lean_ctor_set(v___x_931_, 5, v___x_929_);
lean_ctor_set(v___x_931_, 6, v___x_929_);
lean_ctor_set(v___x_931_, 7, v___x_929_);
lean_ctor_set(v___x_931_, 8, v___x_929_);
lean_ctor_set(v___x_931_, 9, v___x_929_);
lean_ctor_set(v___x_931_, 10, v___x_929_);
return v___x_931_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
v___x_932_ = lean_unsigned_to_nat(32u);
v___x_933_ = lean_mk_empty_array_with_capacity(v___x_932_);
v___x_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
return v___x_934_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4(void){
_start:
{
size_t v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_935_ = ((size_t)5ULL);
v___x_936_ = lean_unsigned_to_nat(0u);
v___x_937_ = lean_unsigned_to_nat(32u);
v___x_938_ = lean_mk_empty_array_with_capacity(v___x_937_);
v___x_939_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3);
v___x_940_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_940_, 0, v___x_939_);
lean_ctor_set(v___x_940_, 1, v___x_938_);
lean_ctor_set(v___x_940_, 2, v___x_936_);
lean_ctor_set(v___x_940_, 3, v___x_936_);
lean_ctor_set_usize(v___x_940_, 4, v___x_935_);
return v___x_940_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_941_ = lean_box(1);
v___x_942_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_943_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
lean_ctor_set(v___x_944_, 1, v___x_942_);
lean_ctor_set(v___x_944_, 2, v___x_941_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v___x_949_; lean_object* v_toCold_950_; lean_object* v_env_951_; lean_object* v_options_952_; uint8_t v___x_953_; lean_object* v_env_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
v___x_949_ = lean_st_ref_get(v___y_947_);
v_toCold_950_ = lean_ctor_get(v___y_946_, 0);
v_env_951_ = lean_ctor_get(v___x_949_, 0);
lean_inc_ref(v_env_951_);
lean_dec(v___x_949_);
v_options_952_ = lean_ctor_get(v_toCold_950_, 2);
v___x_953_ = 0;
v_env_954_ = l_Lean_Environment_setRecordingDeps(v_env_951_, v___x_953_);
v___x_955_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2);
v___x_956_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5);
lean_inc_ref(v_options_952_);
v___x_957_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_957_, 0, v_env_954_);
lean_ctor_set(v___x_957_, 1, v___x_955_);
lean_ctor_set(v___x_957_, 2, v___x_956_);
lean_ctor_set(v___x_957_, 3, v_options_952_);
v___x_958_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
lean_ctor_set(v___x_958_, 1, v_msgData_945_);
v___x_959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v_res_964_; 
v_res_964_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msgData_960_, v___y_961_, v___y_962_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_ref_969_; lean_object* v___x_970_; lean_object* v_a_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_979_; 
v_ref_969_ = lean_ctor_get(v___y_966_, 2);
v___x_970_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_965_, v___y_966_, v___y_967_);
v_a_971_ = lean_ctor_get(v___x_970_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_970_);
if (v_isSharedCheck_979_ == 0)
{
v___x_973_ = v___x_970_;
v_isShared_974_ = v_isSharedCheck_979_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_a_971_);
lean_dec(v___x_970_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_979_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_975_; lean_object* v___x_977_; 
lean_inc(v_ref_969_);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v_ref_969_);
lean_ctor_set(v___x_975_, 1, v_a_971_);
if (v_isShared_974_ == 0)
{
lean_ctor_set_tag(v___x_973_, 1);
lean_ctor_set(v___x_973_, 0, v___x_975_);
v___x_977_ = v___x_973_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_975_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_980_, v___y_981_, v___y_982_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(lean_object* v_x_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
if (lean_obj_tag(v_x_985_) == 0)
{
lean_object* v_a_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v_a_989_ = lean_ctor_get(v_x_985_, 0);
lean_inc(v_a_989_);
lean_dec_ref_known(v_x_985_, 1);
v___x_990_ = l_Lean_stringToMessageData(v_a_989_);
v___x_991_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v___x_990_, v___y_986_, v___y_987_);
return v___x_991_;
}
else
{
lean_object* v_a_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_999_; 
v_a_992_ = lean_ctor_get(v_x_985_, 0);
v_isSharedCheck_999_ = !lean_is_exclusive(v_x_985_);
if (v_isSharedCheck_999_ == 0)
{
v___x_994_ = v_x_985_;
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_a_992_);
lean_dec(v_x_985_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_997_; 
if (v_isShared_995_ == 0)
{
lean_ctor_set_tag(v___x_994_, 0);
v___x_997_ = v___x_994_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_a_992_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg___boxed(lean_object* v_x_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v_x_1000_, v___y_1001_, v___y_1002_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
return v_res_1004_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(lean_object* v_opts_1005_, lean_object* v_opt_1006_){
_start:
{
lean_object* v_name_1007_; lean_object* v_defValue_1008_; lean_object* v_map_1009_; lean_object* v___x_1010_; 
v_name_1007_ = lean_ctor_get(v_opt_1006_, 0);
v_defValue_1008_ = lean_ctor_get(v_opt_1006_, 1);
v_map_1009_ = lean_ctor_get(v_opts_1005_, 0);
v___x_1010_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1009_, v_name_1007_);
if (lean_obj_tag(v___x_1010_) == 0)
{
uint8_t v___x_1011_; 
v___x_1011_ = lean_unbox(v_defValue_1008_);
return v___x_1011_;
}
else
{
lean_object* v_val_1012_; 
v_val_1012_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v___x_1010_, 1);
if (lean_obj_tag(v_val_1012_) == 1)
{
uint8_t v_v_1013_; 
v_v_1013_ = lean_ctor_get_uint8(v_val_1012_, 0);
lean_dec_ref_known(v_val_1012_, 0);
return v_v_1013_;
}
else
{
uint8_t v___x_1014_; 
lean_dec(v_val_1012_);
v___x_1014_ = lean_unbox(v_defValue_1008_);
return v___x_1014_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_1015_, lean_object* v_opt_1016_){
_start:
{
uint8_t v_res_1017_; lean_object* v_r_1018_; 
v_res_1017_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v_opts_1015_, v_opt_1016_);
lean_dec_ref(v_opt_1016_);
lean_dec_ref(v_opts_1015_);
v_r_1018_ = lean_box(v_res_1017_);
return v_r_1018_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1019_ = lean_box(0);
v___x_1020_ = l_Lean_Elab_abortCommandExceptionId;
v___x_1021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
lean_ctor_set(v___x_1021_, 1, v___x_1019_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1023_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0);
v___x_1024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v___y_1025_){
_start:
{
lean_object* v_res_1026_; 
v_res_1026_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
return v_res_1026_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1028_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0));
v___x_1029_ = l_Lean_stringToMessageData(v___x_1028_);
return v___x_1029_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2));
v___x_1032_ = l_Lean_stringToMessageData(v___x_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(lean_object* v_constName_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1037_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1034_);
v___x_1038_ = l_Lean_meta_restrict;
v___x_1039_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v___x_1037_, v___x_1038_);
lean_dec_ref(v___x_1037_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; 
lean_dec(v_constName_1033_);
v___x_1040_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
return v___x_1040_;
}
else
{
lean_object* v___x_1041_; uint8_t v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v_a_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1055_; 
v___x_1041_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1);
v___x_1042_ = 0;
v___x_1043_ = l_Lean_MessageData_ofConstName(v_constName_1033_, v___x_1042_);
v___x_1044_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1041_);
lean_ctor_set(v___x_1044_, 1, v___x_1043_);
v___x_1045_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3);
v___x_1046_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1046_, 0, v___x_1044_);
lean_ctor_set(v___x_1046_, 1, v___x_1045_);
v___x_1047_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v___x_1046_, v___y_1034_, v___y_1035_);
v_a_1048_ = lean_ctor_get(v___x_1047_, 0);
v_isSharedCheck_1055_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1055_ == 0)
{
v___x_1050_ = v___x_1047_;
v_isShared_1051_ = v_isSharedCheck_1055_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_a_1048_);
lean_dec(v___x_1047_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1055_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1053_; 
if (v_isShared_1051_ == 0)
{
v___x_1053_ = v___x_1050_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_a_1048_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1056_, v___y_1057_, v___y_1058_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(lean_object* v_typeName_1061_, lean_object* v_constName_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_){
_start:
{
lean_object* v___x_1066_; lean_object* v_env_1067_; uint8_t v___x_1068_; 
v___x_1066_ = lean_st_ref_get(v___y_1064_);
v_env_1067_ = lean_ctor_get(v___x_1066_, 0);
lean_inc_ref(v_env_1067_);
lean_dec(v___x_1066_);
v___x_1068_ = lean_has_compile_error(v_env_1067_, v_constName_1062_);
lean_dec_ref(v_env_1067_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v_env_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1069_ = lean_st_ref_get(v___y_1064_);
v_env_1070_ = lean_ctor_get(v___x_1069_, 0);
lean_inc_ref(v_env_1070_);
lean_dec(v___x_1069_);
v___x_1071_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1063_);
v___x_1072_ = l_Lean_Environment_evalConstCheck___redArg(v_env_1070_, v___x_1071_, v_typeName_1061_, v_constName_1062_);
lean_dec_ref(v___x_1071_);
lean_dec_ref(v_env_1070_);
v___x_1073_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v___x_1072_, v___y_1063_, v___y_1064_);
return v___x_1073_;
}
else
{
lean_object* v___x_1074_; 
lean_inc(v_constName_1062_);
v___x_1074_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1062_, v___y_1063_, v___y_1064_);
if (lean_obj_tag(v___x_1074_) == 0)
{
lean_object* v___x_1075_; lean_object* v_env_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
lean_dec_ref_known(v___x_1074_, 1);
v___x_1075_ = lean_st_ref_get(v___y_1064_);
v_env_1076_ = lean_ctor_get(v___x_1075_, 0);
lean_inc_ref(v_env_1076_);
lean_dec(v___x_1075_);
v___x_1077_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1063_);
v___x_1078_ = l_Lean_Environment_evalConstCheck___redArg(v_env_1076_, v___x_1077_, v_typeName_1061_, v_constName_1062_);
lean_dec_ref(v___x_1077_);
lean_dec_ref(v_env_1076_);
v___x_1079_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v___x_1078_, v___y_1063_, v___y_1064_);
return v___x_1079_;
}
else
{
lean_object* v_a_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1087_; 
lean_dec(v_constName_1062_);
lean_dec(v_typeName_1061_);
v_a_1080_ = lean_ctor_get(v___x_1074_, 0);
v_isSharedCheck_1087_ = !lean_is_exclusive(v___x_1074_);
if (v_isSharedCheck_1087_ == 0)
{
v___x_1082_ = v___x_1074_;
v_isShared_1083_ = v_isSharedCheck_1087_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_a_1080_);
lean_dec(v___x_1074_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1087_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1085_; 
if (v_isShared_1083_ == 0)
{
v___x_1085_ = v___x_1082_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_a_1080_);
v___x_1085_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
return v___x_1085_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg___boxed(lean_object* v_typeName_1088_, lean_object* v_constName_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v_typeName_1088_, v_constName_1089_, v___y_1090_, v___y_1091_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(lean_object* v_declName_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1102_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1));
v___x_1103_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v___x_1102_, v_declName_1098_, v_a_1099_, v_a_1100_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___boxed(lean_object* v_declName_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(v_declName_1104_, v_a_1105_, v_a_1106_);
lean_dec(v_a_1106_);
lean_dec_ref(v_a_1105_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(lean_object* v_00_u03b1_1109_, lean_object* v_typeName_1110_, lean_object* v_constName_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v___x_1115_; 
v___x_1115_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v_typeName_1110_, v_constName_1111_, v___y_1112_, v___y_1113_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___boxed(lean_object* v_00_u03b1_1116_, lean_object* v_typeName_1117_, lean_object* v_constName_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(v_00_u03b1_1116_, v_typeName_1117_, v_constName_1118_, v___y_1119_, v___y_1120_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(lean_object* v_00_u03b1_1123_, lean_object* v_x_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v_x_1124_, v___y_1125_, v___y_1126_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1129_, lean_object* v_x_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(v_00_u03b1_1129_, v_x_1130_, v___y_1131_, v___y_1132_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(v_00_u03b1_1140_, v___y_1141_, v___y_1142_);
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(lean_object* v_00_u03b1_1145_, lean_object* v_constName_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v___x_1150_; 
v___x_1150_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1146_, v___y_1147_, v___y_1148_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1151_, lean_object* v_constName_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v_res_1156_; 
v_res_1156_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(v_00_u03b1_1151_, v_constName_1152_, v___y_1153_, v___y_1154_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
return v_res_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1157_, lean_object* v_msg_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_1158_, v___y_1159_, v___y_1160_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1163_, lean_object* v_msg_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(v_00_u03b1_1163_, v_msg_1164_, v___y_1165_, v___y_1166_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
return v_res_1168_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(uint8_t v___x_1169_, uint8_t v___x_1170_, lean_object* v_s_1171_){
_start:
{
uint8_t v___x_1174_; 
v___x_1174_ = l_Lean_Syntax_isAtom(v_s_1171_);
if (v___x_1174_ == 0)
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Lean_Syntax_isIdent(v_s_1171_);
if (v___x_1175_ == 0)
{
return v___x_1175_;
}
else
{
goto v___jp_1172_;
}
}
else
{
goto v___jp_1172_;
}
v___jp_1172_:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_Lean_Syntax_getHeadInfo(v_s_1171_);
if (lean_obj_tag(v___x_1173_) == 0)
{
lean_dec_ref_known(v___x_1173_, 4);
return v___x_1169_;
}
else
{
lean_dec(v___x_1173_);
return v___x_1170_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed(lean_object* v___x_1176_, lean_object* v___x_1177_, lean_object* v_s_1178_){
_start:
{
uint8_t v___x_10194__boxed_1179_; uint8_t v___x_10195__boxed_1180_; uint8_t v_res_1181_; lean_object* v_r_1182_; 
v___x_10194__boxed_1179_ = lean_unbox(v___x_1176_);
v___x_10195__boxed_1180_ = lean_unbox(v___x_1177_);
v_res_1181_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(v___x_10194__boxed_1179_, v___x_10195__boxed_1180_, v_s_1178_);
lean_dec(v_s_1178_);
v_r_1182_ = lean_box(v_res_1181_);
return v_r_1182_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1183_ = lean_box(0);
v___x_1184_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
lean_ctor_set(v___x_1185_, 1, v___x_1183_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg(){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0);
v___x_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___boxed(lean_object* v___y_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
return v_res_1190_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(lean_object* v_env_1191_, lean_object* v_nm_1192_){
_start:
{
uint8_t v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = 1;
v___x_1194_ = l_Lean_Environment_contains(v_env_1191_, v_nm_1192_, v___x_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0___boxed(lean_object* v_env_1195_, lean_object* v_nm_1196_){
_start:
{
uint8_t v_res_1197_; lean_object* v_r_1198_; 
v_res_1197_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1195_, v_nm_1196_);
lean_dec(v_nm_1196_);
lean_dec_ref(v_env_1195_);
v_r_1198_ = lean_box(v_res_1197_);
return v_r_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(lean_object* v_env_1199_, lean_object* v_declName_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
uint8_t v___x_1203_; lean_object* v_env_1204_; uint8_t v___x_1205_; 
v___x_1203_ = 0;
v_env_1204_ = l_Lean_Environment_setExporting(v_env_1199_, v___x_1203_);
v___x_1205_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1204_, v_declName_1200_);
if (v___x_1205_ == 0)
{
lean_object* v___x_1206_; uint8_t v___x_1207_; 
lean_inc(v_declName_1200_);
v___x_1206_ = l_Lean_mkPrivateName(v_env_1204_, v_declName_1200_);
v___x_1207_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1204_, v___x_1206_);
lean_dec(v___x_1206_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Lean_privateToUserName_x3f(v_declName_1200_);
if (lean_obj_tag(v___x_1208_) == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_dec_ref(v_env_1204_);
v___x_1209_ = lean_box(v___x_1207_);
v___x_1210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
lean_ctor_set(v___x_1210_, 1, v___y_1202_);
return v___x_1210_;
}
else
{
lean_object* v_val_1211_; uint8_t v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v_val_1211_ = lean_ctor_get(v___x_1208_, 0);
lean_inc(v_val_1211_);
lean_dec_ref_known(v___x_1208_, 1);
v___x_1212_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1204_, v_val_1211_);
lean_dec(v_val_1211_);
lean_dec_ref(v_env_1204_);
v___x_1213_ = lean_box(v___x_1212_);
v___x_1214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1213_);
lean_ctor_set(v___x_1214_, 1, v___y_1202_);
return v___x_1214_;
}
}
else
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
lean_dec_ref(v_env_1204_);
lean_dec(v_declName_1200_);
v___x_1215_ = lean_box(v___x_1207_);
v___x_1216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1216_, 0, v___x_1215_);
lean_ctor_set(v___x_1216_, 1, v___y_1202_);
return v___x_1216_;
}
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_dec_ref(v_env_1204_);
lean_dec(v_declName_1200_);
v___x_1217_ = lean_box(v___x_1205_);
v___x_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
lean_ctor_set(v___x_1218_, 1, v___y_1202_);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed(lean_object* v_env_1219_, lean_object* v_declName_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(v_env_1219_, v_declName_1220_, v___y_1221_, v___y_1222_);
lean_dec_ref(v___y_1221_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(lean_object* v_ref_1224_, lean_object* v_msg_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
lean_object* v_toCold_1229_; lean_object* v_currRecDepth_1230_; lean_object* v_ref_1231_; uint16_t v_optionFlags_1232_; uint8_t v_suppressElabErrors_1233_; uint8_t v_checkDeprecated_1234_; uint8_t v_isRecordingDeps_1235_; lean_object* v_ref_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v_toCold_1229_ = lean_ctor_get(v___y_1226_, 0);
v_currRecDepth_1230_ = lean_ctor_get(v___y_1226_, 1);
v_ref_1231_ = lean_ctor_get(v___y_1226_, 2);
v_optionFlags_1232_ = lean_ctor_get_uint16(v___y_1226_, sizeof(void*)*3);
v_suppressElabErrors_1233_ = lean_ctor_get_uint8(v___y_1226_, sizeof(void*)*3 + 2);
v_checkDeprecated_1234_ = lean_ctor_get_uint8(v___y_1226_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1235_ = lean_ctor_get_uint8(v___y_1226_, sizeof(void*)*3 + 4);
v_ref_1236_ = l_Lean_replaceRef(v_ref_1224_, v_ref_1231_);
lean_inc(v_currRecDepth_1230_);
lean_inc_ref(v_toCold_1229_);
v___x_1237_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1237_, 0, v_toCold_1229_);
lean_ctor_set(v___x_1237_, 1, v_currRecDepth_1230_);
lean_ctor_set(v___x_1237_, 2, v_ref_1236_);
lean_ctor_set_uint16(v___x_1237_, sizeof(void*)*3, v_optionFlags_1232_);
lean_ctor_set_uint8(v___x_1237_, sizeof(void*)*3 + 2, v_suppressElabErrors_1233_);
lean_ctor_set_uint8(v___x_1237_, sizeof(void*)*3 + 3, v_checkDeprecated_1234_);
lean_ctor_set_uint8(v___x_1237_, sizeof(void*)*3 + 4, v_isRecordingDeps_1235_);
v___x_1238_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_1225_, v___x_1237_, v___y_1227_);
lean_dec_ref_known(v___x_1237_, 3);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg___boxed(lean_object* v_ref_1239_, lean_object* v_msg_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_){
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_ref_1239_, v_msg_1240_, v___y_1241_, v___y_1242_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v_ref_1239_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(lean_object* v_env_1245_, lean_object* v_currNamespace_1246_, lean_object* v_openDecls_1247_, lean_object* v_n_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = l_Lean_ResolveName_resolveNamespace(v_env_1245_, v_currNamespace_1246_, v_openDecls_1247_, v_n_1248_);
v___x_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1251_);
lean_ctor_set(v___x_1252_, 1, v___y_1250_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed(lean_object* v_env_1253_, lean_object* v_currNamespace_1254_, lean_object* v_openDecls_1255_, lean_object* v_n_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(v_env_1253_, v_currNamespace_1254_, v_openDecls_1255_, v_n_1256_, v___y_1257_, v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec_ref(v_env_1253_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(lean_object* v_env_1260_, lean_object* v___x_1261_, lean_object* v_currNamespace_1262_, lean_object* v_openDecls_1263_, lean_object* v_n_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = l_Lean_ResolveName_resolveGlobalName(v_env_1260_, v___x_1261_, v_currNamespace_1262_, v_openDecls_1263_, v_n_1264_);
v___x_1268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1267_);
lean_ctor_set(v___x_1268_, 1, v___y_1266_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed(lean_object* v_env_1269_, lean_object* v___x_1270_, lean_object* v_currNamespace_1271_, lean_object* v_openDecls_1272_, lean_object* v_n_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v_res_1276_; 
v_res_1276_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(v_env_1269_, v___x_1270_, v_currNamespace_1271_, v_openDecls_1272_, v_n_1273_, v___y_1274_, v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec_ref(v___x_1270_);
lean_dec_ref(v_env_1269_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(lean_object* v_currNamespace_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v_currNamespace_1277_);
lean_ctor_set(v___x_1280_, 1, v___y_1279_);
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed(lean_object* v_currNamespace_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(v_currNamespace_1281_, v___y_1282_, v___y_1283_);
lean_dec_ref(v___y_1282_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(lean_object* v_x_1285_, lean_object* v___y_1286_){
_start:
{
if (lean_obj_tag(v_x_1285_) == 0)
{
lean_object* v_a_1287_; lean_object* v___x_1288_; 
v_a_1287_ = lean_ctor_get(v_x_1285_, 0);
lean_inc(v_a_1287_);
v___x_1288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1288_, 0, v_a_1287_);
lean_ctor_set(v___x_1288_, 1, v___y_1286_);
return v___x_1288_;
}
else
{
lean_object* v_a_1289_; lean_object* v___x_1290_; 
v_a_1289_ = lean_ctor_get(v_x_1285_, 0);
lean_inc(v_a_1289_);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v_a_1289_);
lean_ctor_set(v___x_1290_, 1, v___y_1286_);
return v___x_1290_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg___boxed(lean_object* v_x_1291_, lean_object* v___y_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v_x_1291_, v___y_1292_);
lean_dec_ref(v_x_1291_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(lean_object* v_env_1294_, lean_object* v_stx_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
lean_object* v___x_1298_; 
v___x_1298_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_1294_, v_stx_1295_, v___y_1296_, v___y_1297_);
if (lean_obj_tag(v___x_1298_) == 0)
{
lean_object* v_a_1299_; 
v_a_1299_ = lean_ctor_get(v___x_1298_, 0);
lean_inc(v_a_1299_);
if (lean_obj_tag(v_a_1299_) == 0)
{
lean_object* v_a_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1308_; 
v_a_1300_ = lean_ctor_get(v___x_1298_, 1);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1308_ == 0)
{
lean_object* v_unused_1309_; 
v_unused_1309_ = lean_ctor_get(v___x_1298_, 0);
lean_dec(v_unused_1309_);
v___x_1302_ = v___x_1298_;
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_a_1300_);
lean_dec(v___x_1298_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = lean_box(0);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 0, v___x_1304_);
v___x_1306_ = v___x_1302_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_a_1300_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
else
{
lean_object* v_val_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1338_; 
v_val_1310_ = lean_ctor_get(v_a_1299_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v_a_1299_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1312_ = v_a_1299_;
v_isShared_1313_ = v_isSharedCheck_1338_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_val_1310_);
lean_dec(v_a_1299_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1338_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v_snd_1314_; 
v_snd_1314_ = lean_ctor_get(v_val_1310_, 1);
lean_inc(v_snd_1314_);
lean_dec(v_val_1310_);
if (lean_obj_tag(v_snd_1314_) == 0)
{
lean_object* v_a_1315_; lean_object* v_a_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1324_; 
lean_del_object(v___x_1312_);
v_a_1315_ = lean_ctor_get(v___x_1298_, 1);
lean_inc(v_a_1315_);
lean_dec_ref_known(v___x_1298_, 2);
v_a_1316_ = lean_ctor_get(v_snd_1314_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_snd_1314_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1318_ = v_snd_1314_;
v_isShared_1319_ = v_isSharedCheck_1324_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_a_1316_);
lean_dec(v_snd_1314_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1324_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1321_; 
if (v_isShared_1319_ == 0)
{
v___x_1321_ = v___x_1318_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_a_1316_);
v___x_1321_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
lean_object* v___x_1322_; 
v___x_1322_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v___x_1321_, v_a_1315_);
lean_dec_ref(v___x_1321_);
return v___x_1322_;
}
}
}
else
{
lean_object* v_a_1325_; lean_object* v_a_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1337_; 
v_a_1325_ = lean_ctor_get(v___x_1298_, 1);
lean_inc(v_a_1325_);
lean_dec_ref_known(v___x_1298_, 2);
v_a_1326_ = lean_ctor_get(v_snd_1314_, 0);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_snd_1314_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1328_ = v_snd_1314_;
v_isShared_1329_ = v_isSharedCheck_1337_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_a_1326_);
lean_dec(v_snd_1314_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1337_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1331_; 
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 0, v_a_1326_);
v___x_1331_ = v___x_1312_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_a_1326_);
v___x_1331_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
lean_object* v___x_1333_; 
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 0, v___x_1331_);
v___x_1333_ = v___x_1328_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v___x_1331_);
v___x_1333_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
lean_object* v___x_1334_; 
v___x_1334_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v___x_1333_, v_a_1325_);
lean_dec_ref(v___x_1333_);
return v___x_1334_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1339_; lean_object* v_a_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1347_; 
v_a_1339_ = lean_ctor_get(v___x_1298_, 0);
v_a_1340_ = lean_ctor_get(v___x_1298_, 1);
v_isSharedCheck_1347_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1342_ = v___x_1298_;
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_a_1340_);
lean_inc(v_a_1339_);
lean_dec(v___x_1298_);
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
v_reuseFailAlloc_1346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_a_1339_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_a_1340_);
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
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed(lean_object* v_env_1348_, lean_object* v_stx_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(v_env_1348_, v_stx_1349_, v___y_1350_, v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec_ref(v_env_1348_);
return v_res_1352_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = l_Lean_maxRecDepthErrorMessage;
v___x_1359_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
return v___x_1359_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1360_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3);
v___x_1361_ = l_Lean_MessageData_ofFormat(v___x_1360_);
return v___x_1361_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4);
v___x_1363_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2));
v___x_1364_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
lean_ctor_set(v___x_1364_, 1, v___x_1362_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(lean_object* v_ref_1365_){
_start:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1367_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5);
v___x_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1368_, 0, v_ref_1365_);
lean_ctor_set(v___x_1368_, 1, v___x_1367_);
v___x_1369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___boxed(lean_object* v_ref_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_ref_1370_);
return v_res_1372_;
}
}
static double _init_l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1373_; double v___x_1374_; 
v___x_1373_ = lean_unsigned_to_nat(0u);
v___x_1374_ = lean_float_of_nat(v___x_1373_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(lean_object* v_cls_1378_, lean_object* v_msg_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_){
_start:
{
lean_object* v_ref_1383_; lean_object* v___x_1384_; lean_object* v_a_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1430_; 
v_ref_1383_ = lean_ctor_get(v___y_1380_, 2);
v___x_1384_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_1379_, v___y_1380_, v___y_1381_);
v_a_1385_ = lean_ctor_get(v___x_1384_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1384_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1387_ = v___x_1384_;
v_isShared_1388_ = v_isSharedCheck_1430_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_a_1385_);
lean_dec(v___x_1384_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1430_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1389_; lean_object* v_traceState_1390_; lean_object* v_env_1391_; lean_object* v_nextMacroScope_1392_; lean_object* v_ngen_1393_; lean_object* v_auxDeclNGen_1394_; lean_object* v_cache_1395_; lean_object* v_recordedDeps_1396_; lean_object* v_messages_1397_; lean_object* v_infoState_1398_; lean_object* v_snapshotTasks_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1429_; 
v___x_1389_ = lean_st_ref_take(v___y_1381_);
v_traceState_1390_ = lean_ctor_get(v___x_1389_, 4);
v_env_1391_ = lean_ctor_get(v___x_1389_, 0);
v_nextMacroScope_1392_ = lean_ctor_get(v___x_1389_, 1);
v_ngen_1393_ = lean_ctor_get(v___x_1389_, 2);
v_auxDeclNGen_1394_ = lean_ctor_get(v___x_1389_, 3);
v_cache_1395_ = lean_ctor_get(v___x_1389_, 5);
v_recordedDeps_1396_ = lean_ctor_get(v___x_1389_, 6);
v_messages_1397_ = lean_ctor_get(v___x_1389_, 7);
v_infoState_1398_ = lean_ctor_get(v___x_1389_, 8);
v_snapshotTasks_1399_ = lean_ctor_get(v___x_1389_, 9);
v_isSharedCheck_1429_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1429_ == 0)
{
v___x_1401_ = v___x_1389_;
v_isShared_1402_ = v_isSharedCheck_1429_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_snapshotTasks_1399_);
lean_inc(v_infoState_1398_);
lean_inc(v_messages_1397_);
lean_inc(v_recordedDeps_1396_);
lean_inc(v_cache_1395_);
lean_inc(v_traceState_1390_);
lean_inc(v_auxDeclNGen_1394_);
lean_inc(v_ngen_1393_);
lean_inc(v_nextMacroScope_1392_);
lean_inc(v_env_1391_);
lean_dec(v___x_1389_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1429_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
uint64_t v_tid_1403_; lean_object* v_traces_1404_; lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1428_; 
v_tid_1403_ = lean_ctor_get_uint64(v_traceState_1390_, sizeof(void*)*1);
v_traces_1404_ = lean_ctor_get(v_traceState_1390_, 0);
v_isSharedCheck_1428_ = !lean_is_exclusive(v_traceState_1390_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1406_ = v_traceState_1390_;
v_isShared_1407_ = v_isSharedCheck_1428_;
goto v_resetjp_1405_;
}
else
{
lean_inc(v_traces_1404_);
lean_dec(v_traceState_1390_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1428_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; double v___x_1410_; uint8_t v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
v___x_1408_ = lean_box(0);
v___x_1409_ = lean_box(0);
v___x_1410_ = lean_float_once(&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0, &l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0);
v___x_1411_ = 0;
v___x_1412_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
v___x_1413_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1413_, 0, v_cls_1378_);
lean_ctor_set(v___x_1413_, 1, v___x_1409_);
lean_ctor_set(v___x_1413_, 2, v___x_1412_);
lean_ctor_set_float(v___x_1413_, sizeof(void*)*3, v___x_1410_);
lean_ctor_set_float(v___x_1413_, sizeof(void*)*3 + 8, v___x_1410_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*3 + 16, v___x_1411_);
v___x_1414_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__2));
v___x_1415_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1413_);
lean_ctor_set(v___x_1415_, 1, v_a_1385_);
lean_ctor_set(v___x_1415_, 2, v___x_1414_);
lean_inc(v_ref_1383_);
v___x_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1416_, 0, v_ref_1383_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v___x_1417_ = l_Lean_PersistentArray_push___redArg(v_traces_1404_, v___x_1416_);
if (v_isShared_1407_ == 0)
{
lean_ctor_set(v___x_1406_, 0, v___x_1417_);
v___x_1419_ = v___x_1406_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1417_);
lean_ctor_set_uint64(v_reuseFailAlloc_1427_, sizeof(void*)*1, v_tid_1403_);
v___x_1419_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v___x_1421_; 
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 4, v___x_1419_);
v___x_1421_ = v___x_1401_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v_env_1391_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v_nextMacroScope_1392_);
lean_ctor_set(v_reuseFailAlloc_1426_, 2, v_ngen_1393_);
lean_ctor_set(v_reuseFailAlloc_1426_, 3, v_auxDeclNGen_1394_);
lean_ctor_set(v_reuseFailAlloc_1426_, 4, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1426_, 5, v_cache_1395_);
lean_ctor_set(v_reuseFailAlloc_1426_, 6, v_recordedDeps_1396_);
lean_ctor_set(v_reuseFailAlloc_1426_, 7, v_messages_1397_);
lean_ctor_set(v_reuseFailAlloc_1426_, 8, v_infoState_1398_);
lean_ctor_set(v_reuseFailAlloc_1426_, 9, v_snapshotTasks_1399_);
v___x_1421_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1422_; lean_object* v___x_1424_; 
v___x_1422_ = lean_st_ref_put(v___y_1381_, v___x_1421_);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 0, v___x_1408_);
v___x_1424_ = v___x_1387_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1408_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___boxed(lean_object* v_cls_1431_, lean_object* v_msg_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_cls_1431_, v_msg_1432_, v___y_1433_, v___y_1434_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(lean_object* v_as_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
if (lean_obj_tag(v_as_1440_) == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = lean_box(0);
v___x_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
return v___x_1445_;
}
else
{
lean_object* v_toCold_1446_; lean_object* v_options_1447_; uint8_t v_hasTrace_1448_; 
v_toCold_1446_ = lean_ctor_get(v___y_1441_, 0);
v_options_1447_ = lean_ctor_get(v_toCold_1446_, 2);
v_hasTrace_1448_ = lean_ctor_get_uint8(v_options_1447_, sizeof(void*)*1);
if (v_hasTrace_1448_ == 0)
{
lean_object* v_tail_1449_; 
v_tail_1449_ = lean_ctor_get(v_as_1440_, 1);
lean_inc(v_tail_1449_);
lean_dec_ref_known(v_as_1440_, 2);
v_as_1440_ = v_tail_1449_;
goto _start;
}
else
{
lean_object* v_head_1451_; lean_object* v_tail_1452_; lean_object* v_fst_1453_; lean_object* v_snd_1454_; lean_object* v_inheritedTraceOptions_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; 
v_head_1451_ = lean_ctor_get(v_as_1440_, 0);
lean_inc(v_head_1451_);
v_tail_1452_ = lean_ctor_get(v_as_1440_, 1);
lean_inc(v_tail_1452_);
lean_dec_ref_known(v_as_1440_, 2);
v_fst_1453_ = lean_ctor_get(v_head_1451_, 0);
lean_inc_n(v_fst_1453_, 2);
v_snd_1454_ = lean_ctor_get(v_head_1451_, 1);
lean_inc(v_snd_1454_);
lean_dec(v_head_1451_);
v_inheritedTraceOptions_1455_ = lean_ctor_get(v_toCold_1446_, 11);
v___x_1456_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1));
v___x_1457_ = l_Lean_Name_append(v___x_1456_, v_fst_1453_);
v___x_1458_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1455_, v_options_1447_, v___x_1457_);
lean_dec(v___x_1457_);
if (v___x_1458_ == 0)
{
lean_dec(v_snd_1454_);
lean_dec(v_fst_1453_);
v_as_1440_ = v_tail_1452_;
goto _start;
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1460_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1460_, 0, v_snd_1454_);
v___x_1461_ = l_Lean_MessageData_ofFormat(v___x_1460_);
v___x_1462_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_fst_1453_, v___x_1461_, v___y_1441_, v___y_1442_);
if (lean_obj_tag(v___x_1462_) == 0)
{
lean_dec_ref_known(v___x_1462_, 1);
v_as_1440_ = v_tail_1452_;
goto _start;
}
else
{
lean_dec(v_tail_1452_);
return v___x_1462_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___boxed(lean_object* v_as_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(v_as_1464_, v___y_1465_, v___y_1466_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
return v_res_1468_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(lean_object* v_keys_1469_, lean_object* v_i_1470_, lean_object* v_k_1471_){
_start:
{
lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1472_ = lean_array_get_size(v_keys_1469_);
v___x_1473_ = lean_nat_dec_lt(v_i_1470_, v___x_1472_);
if (v___x_1473_ == 0)
{
lean_dec(v_i_1470_);
return v___x_1473_;
}
else
{
lean_object* v_k_x27_1474_; uint8_t v___x_1475_; 
v_k_x27_1474_ = lean_array_fget_borrowed(v_keys_1469_, v_i_1470_);
v___x_1475_ = l_Lean_instBEqExtraModUse_beq(v_k_1471_, v_k_x27_1474_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = lean_unsigned_to_nat(1u);
v___x_1477_ = lean_nat_add(v_i_1470_, v___x_1476_);
lean_dec(v_i_1470_);
v_i_1470_ = v___x_1477_;
goto _start;
}
else
{
lean_dec(v_i_1470_);
return v___x_1473_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg___boxed(lean_object* v_keys_1479_, lean_object* v_i_1480_, lean_object* v_k_1481_){
_start:
{
uint8_t v_res_1482_; lean_object* v_r_1483_; 
v_res_1482_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_keys_1479_, v_i_1480_, v_k_1481_);
lean_dec_ref(v_k_1481_);
lean_dec_ref(v_keys_1479_);
v_r_1483_ = lean_box(v_res_1482_);
return v_r_1483_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(lean_object* v_x_1484_, size_t v_x_1485_, lean_object* v_x_1486_){
_start:
{
if (lean_obj_tag(v_x_1484_) == 0)
{
lean_object* v_es_1487_; lean_object* v___x_1488_; size_t v___x_1489_; size_t v___x_1490_; lean_object* v_j_1491_; lean_object* v___x_1492_; 
v_es_1487_ = lean_ctor_get(v_x_1484_, 0);
v___x_1488_ = lean_box(2);
v___x_1489_ = ((size_t)31ULL);
v___x_1490_ = lean_usize_land(v_x_1485_, v___x_1489_);
v_j_1491_ = lean_usize_to_nat(v___x_1490_);
v___x_1492_ = lean_array_get_borrowed(v___x_1488_, v_es_1487_, v_j_1491_);
lean_dec(v_j_1491_);
switch(lean_obj_tag(v___x_1492_))
{
case 0:
{
lean_object* v_key_1493_; uint8_t v___x_1494_; 
v_key_1493_ = lean_ctor_get(v___x_1492_, 0);
v___x_1494_ = l_Lean_instBEqExtraModUse_beq(v_x_1486_, v_key_1493_);
return v___x_1494_;
}
case 1:
{
lean_object* v_node_1495_; size_t v___x_1496_; size_t v___x_1497_; 
v_node_1495_ = lean_ctor_get(v___x_1492_, 0);
v___x_1496_ = ((size_t)5ULL);
v___x_1497_ = lean_usize_shift_right(v_x_1485_, v___x_1496_);
v_x_1484_ = v_node_1495_;
v_x_1485_ = v___x_1497_;
goto _start;
}
default: 
{
uint8_t v___x_1499_; 
v___x_1499_ = 0;
return v___x_1499_;
}
}
}
else
{
lean_object* v_ks_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; 
v_ks_1500_ = lean_ctor_get(v_x_1484_, 0);
v___x_1501_ = lean_unsigned_to_nat(0u);
v___x_1502_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_ks_1500_, v___x_1501_, v_x_1486_);
return v___x_1502_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_x_1503_, lean_object* v_x_1504_, lean_object* v_x_1505_){
_start:
{
size_t v_x_10637__boxed_1506_; uint8_t v_res_1507_; lean_object* v_r_1508_; 
v_x_10637__boxed_1506_ = lean_unbox_usize(v_x_1504_);
lean_dec(v_x_1504_);
v_res_1507_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_1503_, v_x_10637__boxed_1506_, v_x_1505_);
lean_dec_ref(v_x_1505_);
lean_dec_ref(v_x_1503_);
v_r_1508_ = lean_box(v_res_1507_);
return v_r_1508_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(lean_object* v_x_1509_, lean_object* v_x_1510_){
_start:
{
uint64_t v___x_1511_; size_t v___x_1512_; uint8_t v___x_1513_; 
v___x_1511_ = l_Lean_instHashableExtraModUse_hash(v_x_1510_);
v___x_1512_ = lean_uint64_to_usize(v___x_1511_);
v___x_1513_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_1509_, v___x_1512_, v_x_1510_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_x_1514_, lean_object* v_x_1515_){
_start:
{
uint8_t v_res_1516_; lean_object* v_r_1517_; 
v_res_1516_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v_x_1514_, v_x_1515_);
lean_dec_ref(v_x_1515_);
lean_dec_ref(v_x_1514_);
v_r_1517_ = lean_box(v_res_1516_);
return v_r_1517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0(lean_object* v_addEntryFn_1518_, lean_object* v_entry_1519_, lean_object* v_s_1520_){
_start:
{
lean_object* v_importedEntries_1521_; lean_object* v_state_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1530_; 
v_importedEntries_1521_ = lean_ctor_get(v_s_1520_, 0);
v_state_1522_ = lean_ctor_get(v_s_1520_, 1);
v_isSharedCheck_1530_ = !lean_is_exclusive(v_s_1520_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1524_ = v_s_1520_;
v_isShared_1525_ = v_isSharedCheck_1530_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_state_1522_);
lean_inc(v_importedEntries_1521_);
lean_dec(v_s_1520_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1530_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v_state_1526_; lean_object* v___x_1528_; 
v_state_1526_ = lean_apply_2(v_addEntryFn_1518_, v_state_1522_, v_entry_1519_);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 1, v_state_1526_);
v___x_1528_ = v___x_1524_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_importedEntries_1521_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v_state_1526_);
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
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_1532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
return v___x_1532_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1533_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
return v___x_1534_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1535_; 
v___x_1535_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_1535_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1536_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2);
v___x_1537_ = lean_thunk_pure(v___x_1536_);
return v___x_1537_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4(void){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1538_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3);
v___x_1539_ = lean_box(0);
v___x_1540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
lean_ctor_set(v___x_1540_, 1, v___x_1538_);
return v___x_1540_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5(void){
_start:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1541_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4);
v___x_1542_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1541_);
return v___x_1542_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9(void){
_start:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1547_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8));
v___x_1548_ = l_Lean_stringToMessageData(v___x_1547_);
return v___x_1548_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11(void){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10));
v___x_1551_ = l_Lean_stringToMessageData(v___x_1550_);
return v___x_1551_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
v___x_1553_ = l_Lean_stringToMessageData(v___x_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13(void){
_start:
{
lean_object* v_cls_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v_cls_1554_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7));
v___x_1555_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1));
v___x_1556_ = l_Lean_Name_append(v___x_1555_, v_cls_1554_);
return v___x_1556_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15(void){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1558_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14));
v___x_1559_ = l_Lean_stringToMessageData(v___x_1558_);
return v___x_1559_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17(void){
_start:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1561_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16));
v___x_1562_ = l_Lean_stringToMessageData(v___x_1561_);
return v___x_1562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(lean_object* v_mod_1567_, uint8_t v_isMeta_1568_, lean_object* v_hint_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
lean_object* v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1576_; lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___x_1589_; lean_object* v_env_1590_; uint8_t v_isExporting_1591_; lean_object* v_entry_1592_; lean_object* v___x_1593_; lean_object* v_env_1594_; lean_object* v___x_1595_; lean_object* v_toEnvExtension_1596_; lean_object* v_addEntryFn_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v_state_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1678_; 
v___x_1589_ = lean_st_ref_get(v___y_1571_);
v_env_1590_ = lean_ctor_get(v___x_1589_, 0);
lean_inc_ref(v_env_1590_);
lean_dec(v___x_1589_);
v_isExporting_1591_ = lean_ctor_get_uint8(v_env_1590_, sizeof(void*)*13);
lean_dec_ref(v_env_1590_);
lean_inc(v_mod_1567_);
v_entry_1592_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_1592_, 0, v_mod_1567_);
lean_ctor_set_uint8(v_entry_1592_, sizeof(void*)*1, v_isExporting_1591_);
lean_ctor_set_uint8(v_entry_1592_, sizeof(void*)*1 + 1, v_isMeta_1568_);
v___x_1593_ = lean_st_ref_get(v___y_1571_);
v_env_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc_ref(v_env_1594_);
lean_dec(v___x_1593_);
v___x_1595_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_1596_ = lean_ctor_get(v___x_1595_, 0);
v_addEntryFn_1597_ = lean_ctor_get(v___x_1595_, 3);
v___x_1598_ = lean_box(1);
v___x_1599_ = lean_box(0);
v___x_1600_ = 0;
v___x_1601_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5);
v___x_1602_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1601_, v_toEnvExtension_1596_, v_env_1594_, v___x_1598_, v___x_1599_, v___x_1600_);
lean_dec_ref(v_env_1594_);
v_state_1603_ = lean_ctor_get(v___x_1602_, 1);
v_isSharedCheck_1678_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1678_ == 0)
{
lean_object* v_unused_1679_; 
v_unused_1679_ = lean_ctor_get(v___x_1602_, 0);
lean_dec(v_unused_1679_);
v___x_1605_ = v___x_1602_;
v_isShared_1606_ = v_isSharedCheck_1678_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_state_1603_);
lean_dec(v___x_1602_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1678_;
goto v_resetjp_1604_;
}
v___jp_1573_:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1585_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1);
v___x_1586_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1586_, 0, v___y_1584_);
lean_ctor_set(v___x_1586_, 1, v___y_1578_);
lean_ctor_set(v___x_1586_, 2, v___y_1580_);
lean_ctor_set(v___x_1586_, 3, v___y_1577_);
lean_ctor_set(v___x_1586_, 4, v___y_1579_);
lean_ctor_set(v___x_1586_, 5, v___x_1585_);
lean_ctor_set(v___x_1586_, 6, v___y_1575_);
lean_ctor_set(v___x_1586_, 7, v___y_1574_);
lean_ctor_set(v___x_1586_, 8, v___y_1582_);
lean_ctor_set(v___x_1586_, 9, v___y_1583_);
v___x_1587_ = lean_st_ref_put(v___y_1581_, v___x_1586_);
v___x_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1588_, 0, v___y_1576_);
return v___x_1588_;
}
v_resetjp_1604_:
{
lean_object* v_snd_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1676_; 
v_snd_1607_ = lean_ctor_get(v_state_1603_, 1);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_state_1603_);
if (v_isSharedCheck_1676_ == 0)
{
lean_object* v_unused_1677_; 
v_unused_1677_ = lean_ctor_get(v_state_1603_, 0);
lean_dec(v_unused_1677_);
v___x_1609_ = v_state_1603_;
v_isShared_1610_ = v_isSharedCheck_1676_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_snd_1607_);
lean_dec(v_state_1603_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1676_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1611_; uint8_t v___x_1612_; 
v___x_1611_ = lean_thunk_get_own(v_snd_1607_);
lean_dec(v_snd_1607_);
v___x_1612_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v___x_1611_, v_entry_1592_);
lean_dec(v___x_1611_);
if (v___x_1612_ == 0)
{
lean_object* v_toCold_1613_; lean_object* v_options_1614_; lean_object* v_inheritedTraceOptions_1615_; uint8_t v_hasTrace_1616_; lean_object* v___f_1617_; uint8_t v___x_1618_; lean_object* v___y_1620_; 
v_toCold_1613_ = lean_ctor_get(v___y_1570_, 0);
v_options_1614_ = lean_ctor_get(v_toCold_1613_, 2);
v_inheritedTraceOptions_1615_ = lean_ctor_get(v_toCold_1613_, 11);
v_hasTrace_1616_ = lean_ctor_get_uint8(v_options_1614_, sizeof(void*)*1);
lean_inc(v_addEntryFn_1597_);
v___f_1617_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0), 3, 2);
lean_closure_set(v___f_1617_, 0, v_addEntryFn_1597_);
lean_closure_set(v___f_1617_, 1, v_entry_1592_);
v___x_1618_ = 1;
if (v_hasTrace_1616_ == 0)
{
lean_del_object(v___x_1609_);
lean_del_object(v___x_1605_);
lean_dec(v_hint_1569_);
lean_dec(v_mod_1567_);
v___y_1620_ = v___y_1571_;
goto v___jp_1619_;
}
else
{
lean_object* v_cls_1637_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v_cls_1637_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7));
v___x_1661_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13);
v___x_1662_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1615_, v_options_1614_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_del_object(v___x_1609_);
lean_del_object(v___x_1605_);
lean_dec(v_hint_1569_);
lean_dec(v_mod_1567_);
v___y_1620_ = v___y_1571_;
goto v___jp_1619_;
}
else
{
lean_object* v___x_1663_; lean_object* v___y_1665_; 
v___x_1663_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15);
if (v_isExporting_1591_ == 0)
{
lean_object* v___x_1672_; 
v___x_1672_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__20));
v___y_1665_ = v___x_1672_;
goto v___jp_1664_;
}
else
{
lean_object* v___x_1673_; 
v___x_1673_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__21));
v___y_1665_ = v___x_1673_;
goto v___jp_1664_;
}
v___jp_1664_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
lean_inc_ref(v___y_1665_);
v___x_1666_ = l_Lean_stringToMessageData(v___y_1665_);
v___x_1667_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1663_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17);
v___x_1669_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
if (v_isMeta_1568_ == 0)
{
lean_object* v___x_1670_; 
v___x_1670_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18));
v___y_1646_ = v___x_1669_;
v___y_1647_ = v___x_1670_;
goto v___jp_1645_;
}
else
{
lean_object* v___x_1671_; 
v___x_1671_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__19));
v___y_1646_ = v___x_1669_;
v___y_1647_ = v___x_1671_;
goto v___jp_1645_;
}
}
}
v___jp_1638_:
{
lean_object* v___x_1642_; 
if (v_isShared_1610_ == 0)
{
lean_ctor_set_tag(v___x_1609_, 7);
lean_ctor_set(v___x_1609_, 1, v___y_1640_);
lean_ctor_set(v___x_1609_, 0, v___y_1639_);
v___x_1642_ = v___x_1609_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___y_1639_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v___y_1640_);
v___x_1642_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1643_; 
v___x_1643_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_cls_1637_, v___x_1642_, v___y_1570_, v___y_1571_);
if (lean_obj_tag(v___x_1643_) == 0)
{
lean_dec_ref_known(v___x_1643_, 1);
v___y_1620_ = v___y_1571_;
goto v___jp_1619_;
}
else
{
lean_dec_ref(v___f_1617_);
return v___x_1643_;
}
}
}
v___jp_1645_:
{
lean_object* v___x_1648_; lean_object* v___x_1650_; 
lean_inc_ref(v___y_1647_);
v___x_1648_ = l_Lean_stringToMessageData(v___y_1647_);
if (v_isShared_1606_ == 0)
{
lean_ctor_set_tag(v___x_1605_, 7);
lean_ctor_set(v___x_1605_, 1, v___x_1648_);
lean_ctor_set(v___x_1605_, 0, v___y_1646_);
v___x_1650_ = v___x_1605_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___y_1646_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; uint8_t v___x_1655_; 
v___x_1651_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9);
v___x_1652_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1650_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
v___x_1653_ = l_Lean_MessageData_ofName(v_mod_1567_);
v___x_1654_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1652_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
v___x_1655_ = l_Lean_Name_isAnonymous(v_hint_1569_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___x_1656_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11);
v___x_1657_ = l_Lean_MessageData_ofName(v_hint_1569_);
v___x_1658_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1656_);
lean_ctor_set(v___x_1658_, 1, v___x_1657_);
v___y_1639_ = v___x_1654_;
v___y_1640_ = v___x_1658_;
goto v___jp_1638_;
}
else
{
lean_object* v___x_1659_; 
lean_dec(v_hint_1569_);
v___x_1659_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
v___y_1639_ = v___x_1654_;
v___y_1640_ = v___x_1659_;
goto v___jp_1638_;
}
}
}
}
v___jp_1619_:
{
lean_object* v___x_1621_; lean_object* v_env_1622_; lean_object* v_nextMacroScope_1623_; lean_object* v_ngen_1624_; lean_object* v_auxDeclNGen_1625_; lean_object* v_traceState_1626_; lean_object* v_recordedDeps_1627_; lean_object* v_messages_1628_; lean_object* v_infoState_1629_; lean_object* v_snapshotTasks_1630_; lean_object* v_asyncMode_1631_; uint8_t v_logWrites_1632_; lean_object* v___x_1633_; 
v___x_1621_ = lean_st_ref_take(v___y_1620_);
v_env_1622_ = lean_ctor_get(v___x_1621_, 0);
lean_inc_ref(v_env_1622_);
v_nextMacroScope_1623_ = lean_ctor_get(v___x_1621_, 1);
lean_inc(v_nextMacroScope_1623_);
v_ngen_1624_ = lean_ctor_get(v___x_1621_, 2);
lean_inc_ref(v_ngen_1624_);
v_auxDeclNGen_1625_ = lean_ctor_get(v___x_1621_, 3);
lean_inc_ref(v_auxDeclNGen_1625_);
v_traceState_1626_ = lean_ctor_get(v___x_1621_, 4);
lean_inc_ref(v_traceState_1626_);
v_recordedDeps_1627_ = lean_ctor_get(v___x_1621_, 6);
lean_inc_ref(v_recordedDeps_1627_);
v_messages_1628_ = lean_ctor_get(v___x_1621_, 7);
lean_inc_ref(v_messages_1628_);
v_infoState_1629_ = lean_ctor_get(v___x_1621_, 8);
lean_inc_ref(v_infoState_1629_);
v_snapshotTasks_1630_ = lean_ctor_get(v___x_1621_, 9);
lean_inc_ref(v_snapshotTasks_1630_);
lean_dec(v___x_1621_);
v_asyncMode_1631_ = lean_ctor_get(v_toEnvExtension_1596_, 2);
v_logWrites_1632_ = lean_ctor_get_uint8(v_toEnvExtension_1596_, sizeof(void*)*6);
v___x_1633_ = lean_box(0);
if (v_logWrites_1632_ == 0)
{
lean_object* v___x_1634_; 
lean_inc_ref(v_toEnvExtension_1596_);
v___x_1634_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1596_, v_env_1622_, v___f_1617_, v_asyncMode_1631_, v___x_1599_, v___x_1618_);
v___y_1574_ = v_messages_1628_;
v___y_1575_ = v_recordedDeps_1627_;
v___y_1576_ = v___x_1633_;
v___y_1577_ = v_auxDeclNGen_1625_;
v___y_1578_ = v_nextMacroScope_1623_;
v___y_1579_ = v_traceState_1626_;
v___y_1580_ = v_ngen_1624_;
v___y_1581_ = v___y_1620_;
v___y_1582_ = v_infoState_1629_;
v___y_1583_ = v_snapshotTasks_1630_;
v___y_1584_ = v___x_1634_;
goto v___jp_1573_;
}
else
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
lean_inc_ref_n(v_toEnvExtension_1596_, 2);
v___x_1635_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1596_, v_env_1622_);
lean_dec_ref(v_env_1622_);
v___x_1636_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1596_, v___x_1635_, v___f_1617_, v_asyncMode_1631_, v___x_1599_, v___x_1618_);
v___y_1574_ = v_messages_1628_;
v___y_1575_ = v_recordedDeps_1627_;
v___y_1576_ = v___x_1633_;
v___y_1577_ = v_auxDeclNGen_1625_;
v___y_1578_ = v_nextMacroScope_1623_;
v___y_1579_ = v_traceState_1626_;
v___y_1580_ = v_ngen_1624_;
v___y_1581_ = v___y_1620_;
v___y_1582_ = v_infoState_1629_;
v___y_1583_ = v_snapshotTasks_1630_;
v___y_1584_ = v___x_1636_;
goto v___jp_1573_;
}
}
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
lean_del_object(v___x_1609_);
lean_del_object(v___x_1605_);
lean_dec_ref_known(v_entry_1592_, 1);
lean_dec(v_hint_1569_);
lean_dec(v_mod_1567_);
v___x_1674_ = lean_box(0);
v___x_1675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1674_);
return v___x_1675_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___boxed(lean_object* v_mod_1680_, lean_object* v_isMeta_1681_, lean_object* v_hint_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
uint8_t v_isMeta_boxed_1686_; lean_object* v_res_1687_; 
v_isMeta_boxed_1686_ = lean_unbox(v_isMeta_1681_);
v_res_1687_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_mod_1680_, v_isMeta_boxed_1686_, v_hint_1682_, v___y_1683_, v___y_1684_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(lean_object* v_a_1688_, lean_object* v_x_1689_){
_start:
{
if (lean_obj_tag(v_x_1689_) == 0)
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_box(0);
return v___x_1690_;
}
else
{
lean_object* v_key_1691_; lean_object* v_value_1692_; lean_object* v_tail_1693_; uint8_t v___x_1694_; 
v_key_1691_ = lean_ctor_get(v_x_1689_, 0);
v_value_1692_ = lean_ctor_get(v_x_1689_, 1);
v_tail_1693_ = lean_ctor_get(v_x_1689_, 2);
v___x_1694_ = lean_name_eq(v_key_1691_, v_a_1688_);
if (v___x_1694_ == 0)
{
v_x_1689_ = v_tail_1693_;
goto _start;
}
else
{
lean_object* v___x_1696_; 
lean_inc(v_value_1692_);
v___x_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1696_, 0, v_value_1692_);
return v___x_1696_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg___boxed(lean_object* v_a_1697_, lean_object* v_x_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_1697_, v_x_1698_);
lean_dec(v_x_1698_);
lean_dec(v_a_1697_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(lean_object* v_m_1700_, lean_object* v_a_1701_){
_start:
{
lean_object* v_buckets_1702_; lean_object* v___x_1703_; uint64_t v___y_1705_; 
v_buckets_1702_ = lean_ctor_get(v_m_1700_, 1);
v___x_1703_ = lean_array_get_size(v_buckets_1702_);
if (lean_obj_tag(v_a_1701_) == 0)
{
uint64_t v___x_1719_; 
v___x_1719_ = 1723ULL;
v___y_1705_ = v___x_1719_;
goto v___jp_1704_;
}
else
{
uint64_t v_hash_1720_; 
v_hash_1720_ = lean_ctor_get_uint64(v_a_1701_, sizeof(void*)*2);
v___y_1705_ = v_hash_1720_;
goto v___jp_1704_;
}
v___jp_1704_:
{
uint64_t v___x_1706_; uint64_t v___x_1707_; uint64_t v_fold_1708_; uint64_t v___x_1709_; uint64_t v___x_1710_; uint64_t v___x_1711_; size_t v___x_1712_; size_t v___x_1713_; size_t v___x_1714_; size_t v___x_1715_; size_t v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1706_ = 32ULL;
v___x_1707_ = lean_uint64_shift_right(v___y_1705_, v___x_1706_);
v_fold_1708_ = lean_uint64_xor(v___y_1705_, v___x_1707_);
v___x_1709_ = 16ULL;
v___x_1710_ = lean_uint64_shift_right(v_fold_1708_, v___x_1709_);
v___x_1711_ = lean_uint64_xor(v_fold_1708_, v___x_1710_);
v___x_1712_ = lean_uint64_to_usize(v___x_1711_);
v___x_1713_ = lean_usize_of_nat(v___x_1703_);
v___x_1714_ = ((size_t)1ULL);
v___x_1715_ = lean_usize_sub(v___x_1713_, v___x_1714_);
v___x_1716_ = lean_usize_land(v___x_1712_, v___x_1715_);
v___x_1717_ = lean_array_uget_borrowed(v_buckets_1702_, v___x_1716_);
v___x_1718_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_1701_, v___x_1717_);
return v___x_1718_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_m_1721_, lean_object* v_a_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v_m_1721_, v_a_1722_);
lean_dec(v_a_1722_);
lean_dec_ref(v_m_1721_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(lean_object* v___x_1724_, lean_object* v_declName_1725_, lean_object* v_as_1726_, size_t v_sz_1727_, size_t v_i_1728_, lean_object* v_b_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
uint8_t v___x_1733_; 
v___x_1733_ = lean_usize_dec_lt(v_i_1728_, v_sz_1727_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; 
lean_dec(v_declName_1725_);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v_b_1729_);
return v___x_1734_;
}
else
{
lean_object* v___x_1735_; lean_object* v_modules_1736_; lean_object* v___x_1737_; lean_object* v_a_1738_; lean_object* v___x_1739_; lean_object* v_toImport_1740_; lean_object* v_module_1741_; lean_object* v___x_1742_; uint8_t v___x_1743_; lean_object* v___x_1744_; 
v___x_1735_ = l_Lean_Environment_header(v___x_1724_);
v_modules_1736_ = lean_ctor_get(v___x_1735_, 3);
lean_inc_ref(v_modules_1736_);
lean_dec_ref(v___x_1735_);
v___x_1737_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_1738_ = lean_array_uget_borrowed(v_as_1726_, v_i_1728_);
v___x_1739_ = lean_array_get(v___x_1737_, v_modules_1736_, v_a_1738_);
lean_dec_ref(v_modules_1736_);
v_toImport_1740_ = lean_ctor_get(v___x_1739_, 0);
lean_inc_ref(v_toImport_1740_);
lean_dec(v___x_1739_);
v_module_1741_ = lean_ctor_get(v_toImport_1740_, 0);
lean_inc(v_module_1741_);
lean_dec_ref(v_toImport_1740_);
v___x_1742_ = lean_box(0);
v___x_1743_ = 0;
lean_inc(v_declName_1725_);
v___x_1744_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_module_1741_, v___x_1743_, v_declName_1725_, v___y_1730_, v___y_1731_);
if (lean_obj_tag(v___x_1744_) == 0)
{
size_t v___x_1745_; size_t v___x_1746_; 
lean_dec_ref_known(v___x_1744_, 1);
v___x_1745_ = ((size_t)1ULL);
v___x_1746_ = lean_usize_add(v_i_1728_, v___x_1745_);
v_i_1728_ = v___x_1746_;
v_b_1729_ = v___x_1742_;
goto _start;
}
else
{
lean_dec(v_declName_1725_);
return v___x_1744_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4___boxed(lean_object* v___x_1748_, lean_object* v_declName_1749_, lean_object* v_as_1750_, lean_object* v_sz_1751_, lean_object* v_i_1752_, lean_object* v_b_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
size_t v_sz_boxed_1757_; size_t v_i_boxed_1758_; lean_object* v_res_1759_; 
v_sz_boxed_1757_ = lean_unbox_usize(v_sz_1751_);
lean_dec(v_sz_1751_);
v_i_boxed_1758_ = lean_unbox_usize(v_i_1752_);
lean_dec(v_i_1752_);
v_res_1759_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(v___x_1748_, v_declName_1749_, v_as_1750_, v_sz_boxed_1757_, v_i_boxed_1758_, v_b_1753_, v___y_1754_, v___y_1755_);
lean_dec(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec_ref(v_as_1750_);
lean_dec_ref(v___x_1748_);
return v_res_1759_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1760_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1761_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0);
v___x_1762_ = lean_thunk_pure(v___x_1761_);
return v___x_1762_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1763_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1);
v___x_1764_ = lean_box(0);
v___x_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
lean_ctor_set(v___x_1765_, 1, v___x_1763_);
return v___x_1765_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1766_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2);
v___x_1767_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1766_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(lean_object* v_declName_1770_, uint8_t v_isMeta_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
lean_object* v___x_1775_; lean_object* v_env_1779_; lean_object* v___y_1781_; lean_object* v___x_1794_; 
v___x_1775_ = lean_st_ref_get(v___y_1773_);
v_env_1779_ = lean_ctor_get(v___x_1775_, 0);
lean_inc_ref(v_env_1779_);
lean_dec(v___x_1775_);
v___x_1794_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1779_, v_declName_1770_);
if (lean_obj_tag(v___x_1794_) == 0)
{
lean_dec_ref(v_env_1779_);
lean_dec(v_declName_1770_);
goto v___jp_1776_;
}
else
{
lean_object* v_val_1795_; lean_object* v___x_1796_; lean_object* v_modules_1797_; lean_object* v___x_1798_; uint8_t v___x_1799_; 
v_val_1795_ = lean_ctor_get(v___x_1794_, 0);
lean_inc(v_val_1795_);
lean_dec_ref_known(v___x_1794_, 1);
v___x_1796_ = l_Lean_Environment_header(v_env_1779_);
v_modules_1797_ = lean_ctor_get(v___x_1796_, 3);
lean_inc_ref(v_modules_1797_);
lean_dec_ref(v___x_1796_);
v___x_1798_ = lean_array_get_size(v_modules_1797_);
v___x_1799_ = lean_nat_dec_lt(v_val_1795_, v___x_1798_);
if (v___x_1799_ == 0)
{
lean_dec_ref(v_modules_1797_);
lean_dec(v_val_1795_);
lean_dec_ref(v_env_1779_);
lean_dec(v_declName_1770_);
goto v___jp_1776_;
}
else
{
lean_object* v___x_1800_; lean_object* v___x_1801_; uint8_t v___y_1803_; 
v___x_1800_ = lean_array_fget(v_modules_1797_, v_val_1795_);
lean_dec(v_val_1795_);
lean_dec_ref(v_modules_1797_);
v___x_1801_ = lean_st_ref_get(v___y_1773_);
if (v_isMeta_1771_ == 0)
{
lean_dec(v___x_1801_);
v___y_1803_ = v_isMeta_1771_;
goto v___jp_1802_;
}
else
{
lean_object* v_env_1820_; lean_object* v___x_1821_; uint8_t v___x_1822_; 
v_env_1820_ = lean_ctor_get(v___x_1801_, 0);
lean_inc_ref(v_env_1820_);
lean_dec(v___x_1801_);
v___x_1821_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1820_, v_declName_1770_);
lean_inc(v_declName_1770_);
v___x_1822_ = l_Lean_isMarkedMeta(v_env_1820_, v_declName_1770_, v___x_1821_);
lean_dec(v___x_1821_);
lean_dec_ref(v_env_1820_);
if (v___x_1822_ == 0)
{
v___y_1803_ = v_isMeta_1771_;
goto v___jp_1802_;
}
else
{
uint8_t v___x_1823_; 
v___x_1823_ = 0;
v___y_1803_ = v___x_1823_;
goto v___jp_1802_;
}
}
v___jp_1802_:
{
lean_object* v_toImport_1804_; lean_object* v_module_1805_; lean_object* v___x_1806_; 
v_toImport_1804_ = lean_ctor_get(v___x_1800_, 0);
lean_inc_ref(v_toImport_1804_);
lean_dec(v___x_1800_);
v_module_1805_ = lean_ctor_get(v_toImport_1804_, 0);
lean_inc(v_module_1805_);
lean_dec_ref(v_toImport_1804_);
lean_inc(v_declName_1770_);
v___x_1806_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_module_1805_, v___y_1803_, v_declName_1770_, v___y_1772_, v___y_1773_);
if (lean_obj_tag(v___x_1806_) == 0)
{
lean_object* v___x_1807_; lean_object* v_toEnvExtension_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; uint8_t v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v_state_1814_; lean_object* v_snd_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
lean_dec_ref_known(v___x_1806_, 1);
v___x_1807_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1808_ = lean_ctor_get(v___x_1807_, 0);
v___x_1809_ = lean_box(1);
v___x_1810_ = lean_box(0);
v___x_1811_ = 0;
v___x_1812_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3);
v___x_1813_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1812_, v_toEnvExtension_1808_, v_env_1779_, v___x_1809_, v___x_1810_, v___x_1811_);
v_state_1814_ = lean_ctor_get(v___x_1813_, 1);
lean_inc(v_state_1814_);
lean_dec(v___x_1813_);
v_snd_1815_ = lean_ctor_get(v_state_1814_, 1);
lean_inc(v_snd_1815_);
lean_dec(v_state_1814_);
v___x_1816_ = lean_thunk_get_own(v_snd_1815_);
lean_dec(v_snd_1815_);
v___x_1817_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v___x_1816_, v_declName_1770_);
lean_dec(v___x_1816_);
if (lean_obj_tag(v___x_1817_) == 0)
{
lean_object* v___x_1818_; 
v___x_1818_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__4));
v___y_1781_ = v___x_1818_;
goto v___jp_1780_;
}
else
{
lean_object* v_val_1819_; 
v_val_1819_ = lean_ctor_get(v___x_1817_, 0);
lean_inc(v_val_1819_);
lean_dec_ref_known(v___x_1817_, 1);
v___y_1781_ = v_val_1819_;
goto v___jp_1780_;
}
}
else
{
lean_dec_ref(v_env_1779_);
lean_dec(v_declName_1770_);
return v___x_1806_;
}
}
}
}
v___jp_1776_:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; 
v___x_1777_ = lean_box(0);
v___x_1778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
return v___x_1778_;
}
v___jp_1780_:
{
lean_object* v___x_1782_; size_t v_sz_1783_; size_t v___x_1784_; lean_object* v___x_1785_; 
v___x_1782_ = lean_box(0);
v_sz_1783_ = lean_array_size(v___y_1781_);
v___x_1784_ = ((size_t)0ULL);
v___x_1785_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(v_env_1779_, v_declName_1770_, v___y_1781_, v_sz_1783_, v___x_1784_, v___x_1782_, v___y_1772_, v___y_1773_);
lean_dec_ref(v___y_1781_);
lean_dec_ref(v_env_1779_);
if (lean_obj_tag(v___x_1785_) == 0)
{
lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1792_; 
v_isSharedCheck_1792_ = !lean_is_exclusive(v___x_1785_);
if (v_isSharedCheck_1792_ == 0)
{
lean_object* v_unused_1793_; 
v_unused_1793_ = lean_ctor_get(v___x_1785_, 0);
lean_dec(v_unused_1793_);
v___x_1787_ = v___x_1785_;
v_isShared_1788_ = v_isSharedCheck_1792_;
goto v_resetjp_1786_;
}
else
{
lean_dec(v___x_1785_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1792_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___x_1790_; 
if (v_isShared_1788_ == 0)
{
lean_ctor_set(v___x_1787_, 0, v___x_1782_);
v___x_1790_ = v___x_1787_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1782_);
v___x_1790_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
return v___x_1790_;
}
}
}
else
{
return v___x_1785_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___boxed(lean_object* v_declName_1824_, lean_object* v_isMeta_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
uint8_t v_isMeta_boxed_1829_; lean_object* v_res_1830_; 
v_isMeta_boxed_1829_ = lean_unbox(v_isMeta_1825_);
v_res_1830_ = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(v_declName_1824_, v_isMeta_boxed_1829_, v___y_1826_, v___y_1827_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
return v_res_1830_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(lean_object* v_as_x27_1831_, lean_object* v_b_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_){
_start:
{
if (lean_obj_tag(v_as_x27_1831_) == 0)
{
lean_object* v___x_1836_; 
v___x_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1836_, 0, v_b_1832_);
return v___x_1836_;
}
else
{
lean_object* v_head_1837_; lean_object* v_tail_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; lean_object* v___x_1841_; 
v_head_1837_ = lean_ctor_get(v_as_x27_1831_, 0);
v_tail_1838_ = lean_ctor_get(v_as_x27_1831_, 1);
v___x_1839_ = lean_box(0);
v___x_1840_ = 1;
lean_inc(v_head_1837_);
v___x_1841_ = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(v_head_1837_, v___x_1840_, v___y_1833_, v___y_1834_);
if (lean_obj_tag(v___x_1841_) == 0)
{
lean_dec_ref_known(v___x_1841_, 1);
v_as_x27_1831_ = v_tail_1838_;
v_b_1832_ = v___x_1839_;
goto _start;
}
else
{
return v___x_1841_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg___boxed(lean_object* v_as_x27_1843_, lean_object* v_b_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_as_x27_1843_, v_b_1844_, v___y_1845_, v___y_1846_);
lean_dec(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_dec(v_as_x27_1843_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(lean_object* v_x_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_){
_start:
{
lean_object* v___x_1854_; lean_object* v_toCold_1855_; lean_object* v_env_1856_; lean_object* v_currRecDepth_1857_; lean_object* v_ref_1858_; lean_object* v_maxRecDepth_1859_; lean_object* v_currNamespace_1860_; lean_object* v_openDecls_1861_; lean_object* v_quotContext_1862_; lean_object* v_currMacroScope_1863_; lean_object* v___f_1864_; lean_object* v___f_1865_; lean_object* v___x_1866_; lean_object* v___f_1867_; lean_object* v___f_1868_; lean_object* v___f_1869_; lean_object* v_methods_1870_; lean_object* v___x_1871_; lean_object* v_nextMacroScope_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1854_ = lean_st_ref_get(v___y_1852_);
v_toCold_1855_ = lean_ctor_get(v___y_1851_, 0);
v_env_1856_ = lean_ctor_get(v___x_1854_, 0);
lean_inc_ref_n(v_env_1856_, 4);
lean_dec(v___x_1854_);
v_currRecDepth_1857_ = lean_ctor_get(v___y_1851_, 1);
v_ref_1858_ = lean_ctor_get(v___y_1851_, 2);
v_maxRecDepth_1859_ = lean_ctor_get(v_toCold_1855_, 3);
v_currNamespace_1860_ = lean_ctor_get(v_toCold_1855_, 4);
v_openDecls_1861_ = lean_ctor_get(v_toCold_1855_, 5);
v_quotContext_1862_ = lean_ctor_get(v_toCold_1855_, 8);
v_currMacroScope_1863_ = lean_ctor_get(v_toCold_1855_, 9);
v___f_1864_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_1864_, 0, v_env_1856_);
v___f_1865_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_1865_, 0, v_env_1856_);
v___x_1866_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1851_);
lean_inc_n(v_currNamespace_1860_, 3);
v___f_1867_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1867_, 0, v_currNamespace_1860_);
lean_inc_n(v_openDecls_1861_, 2);
v___f_1868_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_1868_, 0, v_env_1856_);
lean_closure_set(v___f_1868_, 1, v___x_1866_);
lean_closure_set(v___f_1868_, 2, v_currNamespace_1860_);
lean_closure_set(v___f_1868_, 3, v_openDecls_1861_);
v___f_1869_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_1869_, 0, v_env_1856_);
lean_closure_set(v___f_1869_, 1, v_currNamespace_1860_);
lean_closure_set(v___f_1869_, 2, v_openDecls_1861_);
v_methods_1870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_1870_, 0, v___f_1865_);
lean_ctor_set(v_methods_1870_, 1, v___f_1867_);
lean_ctor_set(v_methods_1870_, 2, v___f_1864_);
lean_ctor_set(v_methods_1870_, 3, v___f_1869_);
lean_ctor_set(v_methods_1870_, 4, v___f_1868_);
v___x_1871_ = lean_st_ref_get(v___y_1852_);
v_nextMacroScope_1872_ = lean_ctor_get(v___x_1871_, 1);
lean_inc(v_nextMacroScope_1872_);
lean_dec(v___x_1871_);
lean_inc(v_ref_1858_);
lean_inc(v_maxRecDepth_1859_);
lean_inc(v_currRecDepth_1857_);
lean_inc(v_currMacroScope_1863_);
lean_inc(v_quotContext_1862_);
v___x_1873_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1873_, 0, v_methods_1870_);
lean_ctor_set(v___x_1873_, 1, v_quotContext_1862_);
lean_ctor_set(v___x_1873_, 2, v_currMacroScope_1863_);
lean_ctor_set(v___x_1873_, 3, v_currRecDepth_1857_);
lean_ctor_set(v___x_1873_, 4, v_maxRecDepth_1859_);
lean_ctor_set(v___x_1873_, 5, v_ref_1858_);
v___x_1874_ = lean_box(0);
v___x_1875_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1875_, 0, v_nextMacroScope_1872_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
lean_ctor_set(v___x_1875_, 2, v___x_1874_);
v___x_1876_ = lean_apply_2(v_x_1850_, v___x_1873_, v___x_1875_);
if (lean_obj_tag(v___x_1876_) == 0)
{
lean_object* v_a_1877_; lean_object* v_a_1878_; lean_object* v_macroScope_1879_; lean_object* v_traceMsgs_1880_; lean_object* v_expandedMacroDecls_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; 
v_a_1877_ = lean_ctor_get(v___x_1876_, 1);
lean_inc(v_a_1877_);
v_a_1878_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_a_1878_);
lean_dec_ref_known(v___x_1876_, 2);
v_macroScope_1879_ = lean_ctor_get(v_a_1877_, 0);
lean_inc(v_macroScope_1879_);
v_traceMsgs_1880_ = lean_ctor_get(v_a_1877_, 1);
lean_inc(v_traceMsgs_1880_);
v_expandedMacroDecls_1881_ = lean_ctor_get(v_a_1877_, 2);
lean_inc(v_expandedMacroDecls_1881_);
lean_dec(v_a_1877_);
v___x_1882_ = lean_box(0);
v___x_1883_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_expandedMacroDecls_1881_, v___x_1882_, v___y_1851_, v___y_1852_);
lean_dec(v_expandedMacroDecls_1881_);
if (lean_obj_tag(v___x_1883_) == 0)
{
lean_object* v___x_1884_; lean_object* v_env_1885_; lean_object* v_ngen_1886_; lean_object* v_auxDeclNGen_1887_; lean_object* v_traceState_1888_; lean_object* v_cache_1889_; lean_object* v_recordedDeps_1890_; lean_object* v_messages_1891_; lean_object* v_infoState_1892_; lean_object* v_snapshotTasks_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1919_; 
lean_dec_ref_known(v___x_1883_, 1);
v___x_1884_ = lean_st_ref_take(v___y_1852_);
v_env_1885_ = lean_ctor_get(v___x_1884_, 0);
v_ngen_1886_ = lean_ctor_get(v___x_1884_, 2);
v_auxDeclNGen_1887_ = lean_ctor_get(v___x_1884_, 3);
v_traceState_1888_ = lean_ctor_get(v___x_1884_, 4);
v_cache_1889_ = lean_ctor_get(v___x_1884_, 5);
v_recordedDeps_1890_ = lean_ctor_get(v___x_1884_, 6);
v_messages_1891_ = lean_ctor_get(v___x_1884_, 7);
v_infoState_1892_ = lean_ctor_get(v___x_1884_, 8);
v_snapshotTasks_1893_ = lean_ctor_get(v___x_1884_, 9);
v_isSharedCheck_1919_ = !lean_is_exclusive(v___x_1884_);
if (v_isSharedCheck_1919_ == 0)
{
lean_object* v_unused_1920_; 
v_unused_1920_ = lean_ctor_get(v___x_1884_, 1);
lean_dec(v_unused_1920_);
v___x_1895_ = v___x_1884_;
v_isShared_1896_ = v_isSharedCheck_1919_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_snapshotTasks_1893_);
lean_inc(v_infoState_1892_);
lean_inc(v_messages_1891_);
lean_inc(v_recordedDeps_1890_);
lean_inc(v_cache_1889_);
lean_inc(v_traceState_1888_);
lean_inc(v_auxDeclNGen_1887_);
lean_inc(v_ngen_1886_);
lean_inc(v_env_1885_);
lean_dec(v___x_1884_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1919_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1898_; 
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 1, v_macroScope_1879_);
v___x_1898_ = v___x_1895_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_env_1885_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_macroScope_1879_);
lean_ctor_set(v_reuseFailAlloc_1918_, 2, v_ngen_1886_);
lean_ctor_set(v_reuseFailAlloc_1918_, 3, v_auxDeclNGen_1887_);
lean_ctor_set(v_reuseFailAlloc_1918_, 4, v_traceState_1888_);
lean_ctor_set(v_reuseFailAlloc_1918_, 5, v_cache_1889_);
lean_ctor_set(v_reuseFailAlloc_1918_, 6, v_recordedDeps_1890_);
lean_ctor_set(v_reuseFailAlloc_1918_, 7, v_messages_1891_);
lean_ctor_set(v_reuseFailAlloc_1918_, 8, v_infoState_1892_);
lean_ctor_set(v_reuseFailAlloc_1918_, 9, v_snapshotTasks_1893_);
v___x_1898_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1899_ = lean_st_ref_put(v___y_1852_, v___x_1898_);
v___x_1900_ = l_List_reverse___redArg(v_traceMsgs_1880_);
v___x_1901_ = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(v___x_1900_, v___y_1851_, v___y_1852_);
if (lean_obj_tag(v___x_1901_) == 0)
{
lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1908_; 
v_isSharedCheck_1908_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1908_ == 0)
{
lean_object* v_unused_1909_; 
v_unused_1909_ = lean_ctor_get(v___x_1901_, 0);
lean_dec(v_unused_1909_);
v___x_1903_ = v___x_1901_;
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
else
{
lean_dec(v___x_1901_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1906_; 
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 0, v_a_1878_);
v___x_1906_ = v___x_1903_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v_a_1878_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
}
else
{
lean_object* v_a_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1917_; 
lean_dec(v_a_1878_);
v_a_1910_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1912_ = v___x_1901_;
v_isShared_1913_ = v_isSharedCheck_1917_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_a_1910_);
lean_dec(v___x_1901_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1917_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v___x_1915_; 
if (v_isShared_1913_ == 0)
{
v___x_1915_ = v___x_1912_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v_a_1910_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
return v___x_1915_;
}
}
}
}
}
}
else
{
lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1928_; 
lean_dec(v_traceMsgs_1880_);
lean_dec(v_macroScope_1879_);
lean_dec(v_a_1878_);
v_a_1921_ = lean_ctor_get(v___x_1883_, 0);
v_isSharedCheck_1928_ = !lean_is_exclusive(v___x_1883_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1923_ = v___x_1883_;
v_isShared_1924_ = v_isSharedCheck_1928_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1883_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1928_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1926_; 
if (v_isShared_1924_ == 0)
{
v___x_1926_ = v___x_1923_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v_a_1921_);
v___x_1926_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
return v___x_1926_;
}
}
}
}
else
{
lean_object* v_a_1929_; 
v_a_1929_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_a_1929_);
lean_dec_ref_known(v___x_1876_, 2);
if (lean_obj_tag(v_a_1929_) == 0)
{
lean_object* v_a_1930_; lean_object* v_a_1931_; lean_object* v___x_1932_; uint8_t v___x_1933_; 
v_a_1930_ = lean_ctor_get(v_a_1929_, 0);
lean_inc(v_a_1930_);
v_a_1931_ = lean_ctor_get(v_a_1929_, 1);
lean_inc_ref(v_a_1931_);
lean_dec_ref_known(v_a_1929_, 2);
v___x_1932_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0));
v___x_1933_ = lean_string_dec_eq(v_a_1931_, v___x_1932_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1934_, 0, v_a_1931_);
v___x_1935_ = l_Lean_MessageData_ofFormat(v___x_1934_);
v___x_1936_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_a_1930_, v___x_1935_, v___y_1851_, v___y_1852_);
lean_dec(v_a_1930_);
return v___x_1936_;
}
else
{
lean_object* v___x_1937_; 
lean_dec_ref(v_a_1931_);
v___x_1937_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_a_1930_);
return v___x_1937_;
}
}
else
{
lean_object* v___x_1938_; 
v___x_1938_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
return v___x_1938_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___boxed(lean_object* v_x_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v_x_1939_, v___y_1940_, v___y_1941_);
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
return v_res_1943_;
}
}
static lean_object* _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2(void){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1947_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1));
v___x_1948_ = l_Lean_MessageData_ofFormat(v___x_1947_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(lean_object* v_stx_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
lean_object* v___y_1954_; lean_object* v_a_1955_; lean_object* v___x_1959_; lean_object* v_env_1963_; lean_object* v___x_1964_; lean_object* v_toEnvExtension_1965_; lean_object* v_asyncMode_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v_state_1971_; lean_object* v_snd_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1959_ = lean_st_ref_get(v_a_1951_);
v_env_1963_ = lean_ctor_get(v___x_1959_, 0);
lean_inc_ref(v_env_1963_);
lean_dec(v___x_1959_);
v___x_1964_ = l_Lean_Elab_deprecatedSyntaxReplacementExt;
v_toEnvExtension_1965_ = lean_ctor_get(v___x_1964_, 0);
v_asyncMode_1966_ = lean_ctor_get(v_toEnvExtension_1965_, 2);
v___x_1967_ = lean_box(0);
v___x_1968_ = 0;
v___x_1969_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_1970_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1969_, v_toEnvExtension_1965_, v_env_1963_, v_asyncMode_1966_, v___x_1967_, v___x_1968_);
v_state_1971_ = lean_ctor_get(v___x_1970_, 1);
lean_inc(v_state_1971_);
lean_dec(v___x_1970_);
v_snd_1972_ = lean_ctor_get(v_state_1971_, 1);
lean_inc(v_snd_1972_);
lean_dec(v_state_1971_);
v___x_1973_ = lean_thunk_get_own(v_snd_1972_);
lean_dec(v_snd_1972_);
lean_inc(v_stx_1949_);
v___x_1974_ = l_Lean_Syntax_getKind(v_stx_1949_);
v___x_1975_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1973_, v___x_1974_);
lean_dec(v___x_1973_);
if (lean_obj_tag(v___x_1975_) == 1)
{
lean_object* v_val_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_2080_; 
v_val_1976_ = lean_ctor_get(v___x_1975_, 0);
v_isSharedCheck_2080_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_1978_ = v___x_1975_;
v_isShared_1979_ = v_isSharedCheck_2080_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_val_1976_);
lean_dec(v___x_1975_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_2080_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; uint8_t v___x_1983_; 
v___x_1980_ = l_Lean_Parser_getSyntaxNodeKindCategories(v_env_1963_, v___x_1974_);
lean_dec_ref(v_env_1963_);
v___x_1981_ = lean_array_get_size(v___x_1980_);
v___x_1982_ = lean_unsigned_to_nat(1u);
v___x_1983_ = lean_nat_dec_eq(v___x_1981_, v___x_1982_);
if (v___x_1983_ == 0)
{
lean_object* v___x_1984_; lean_object* v___x_1986_; 
lean_dec_ref(v___x_1980_);
lean_dec(v_val_1976_);
lean_dec(v_stx_1949_);
v___x_1984_ = l_Lean_MessageData_nil;
if (v_isShared_1979_ == 0)
{
lean_ctor_set_tag(v___x_1978_, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1984_);
v___x_1986_ = v___x_1978_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v___x_1984_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
else
{
lean_object* v___x_1988_; 
v___x_1988_ = l_Lean_Syntax_getRange_x3f(v_stx_1949_, v___x_1983_);
if (lean_obj_tag(v___x_1988_) == 1)
{
lean_object* v_toCold_1989_; lean_object* v_val_1990_; lean_object* v___x_1992_; uint8_t v_isShared_1993_; uint8_t v_isSharedCheck_2075_; 
lean_del_object(v___x_1978_);
v_toCold_1989_ = lean_ctor_get(v_a_1950_, 0);
v_val_1990_ = lean_ctor_get(v___x_1988_, 0);
v_isSharedCheck_2075_ = !lean_is_exclusive(v___x_1988_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_1992_ = v___x_1988_;
v_isShared_1993_ = v_isSharedCheck_2075_;
goto v_resetjp_1991_;
}
else
{
lean_inc(v_val_1990_);
lean_dec(v___x_1988_);
v___x_1992_ = lean_box(0);
v_isShared_1993_ = v_isSharedCheck_2075_;
goto v_resetjp_1991_;
}
v_resetjp_1991_:
{
lean_object* v_currRecDepth_1994_; lean_object* v_ref_1995_; uint16_t v_optionFlags_1996_; uint8_t v_suppressElabErrors_1997_; uint8_t v_checkDeprecated_1998_; uint8_t v_isRecordingDeps_1999_; lean_object* v_fileMap_2000_; lean_object* v___x_2001_; 
v_currRecDepth_1994_ = lean_ctor_get(v_a_1950_, 1);
v_ref_1995_ = lean_ctor_get(v_a_1950_, 2);
v_optionFlags_1996_ = lean_ctor_get_uint16(v_a_1950_, sizeof(void*)*3);
v_suppressElabErrors_1997_ = lean_ctor_get_uint8(v_a_1950_, sizeof(void*)*3 + 2);
v_checkDeprecated_1998_ = lean_ctor_get_uint8(v_a_1950_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1999_ = lean_ctor_get_uint8(v_a_1950_, sizeof(void*)*3 + 4);
v_fileMap_2000_ = lean_ctor_get(v_toCold_1989_, 1);
v___x_2001_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1949_, v___x_1983_, v___x_1983_);
if (lean_obj_tag(v___x_2001_) == 0)
{
lean_del_object(v___x_1992_);
lean_dec(v_val_1990_);
lean_dec_ref(v___x_1980_);
lean_dec(v_val_1976_);
lean_dec(v_stx_1949_);
goto v___jp_1960_;
}
else
{
lean_object* v_val_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2074_; 
v_val_2002_ = lean_ctor_get(v___x_2001_, 0);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___x_2001_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2004_ = v___x_2001_;
v_isShared_2005_ = v_isSharedCheck_2074_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_val_2002_);
lean_dec(v___x_2001_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2074_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v_str_2006_; lean_object* v_source_2007_; uint8_t v___x_2008_; 
v_str_2006_ = lean_ctor_get(v_val_2002_, 0);
lean_inc_ref(v_str_2006_);
lean_dec(v_val_2002_);
v_source_2007_ = lean_ctor_get(v_fileMap_2000_, 0);
v___x_2008_ = lean_string_dec_eq(v_str_2006_, v_source_2007_);
lean_dec_ref(v_str_2006_);
if (v___x_2008_ == 0)
{
lean_del_object(v___x_2004_);
lean_del_object(v___x_1992_);
lean_dec(v_val_1990_);
lean_dec_ref(v___x_1980_);
lean_dec(v_val_1976_);
lean_dec(v_stx_1949_);
goto v___jp_1960_;
}
else
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___f_2011_; lean_object* v___x_2012_; 
v___x_2009_ = lean_box(v___x_1968_);
v___x_2010_ = lean_box(v___x_2008_);
v___f_2011_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2011_, 0, v___x_2009_);
lean_closure_set(v___f_2011_, 1, v___x_2010_);
lean_inc(v_stx_1949_);
v___x_2012_ = l_Lean_Syntax_find_x3f(v_stx_1949_, v___f_2011_);
if (lean_obj_tag(v___x_2012_) == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2013_ = lean_unsigned_to_nat(0u);
v___x_2014_ = lean_array_fget(v___x_1980_, v___x_2013_);
lean_dec_ref(v___x_1980_);
v___x_2015_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(v_val_1976_, v_a_1950_, v_a_1951_);
if (lean_obj_tag(v___x_2015_) == 0)
{
lean_object* v_a_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v_ref_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
v_a_2016_ = lean_ctor_get(v___x_2015_, 0);
lean_inc(v_a_2016_);
lean_dec_ref_known(v___x_2015_, 1);
lean_inc(v_stx_1949_);
v___x_2017_ = l_Lean_Syntax_unsetTrailing(v_stx_1949_);
v___x_2018_ = lean_apply_1(v_a_2016_, v___x_2017_);
v_ref_2019_ = l_Lean_replaceRef(v_stx_1949_, v_ref_1995_);
lean_inc(v_currRecDepth_1994_);
lean_inc_ref(v_toCold_1989_);
v___x_2020_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2020_, 0, v_toCold_1989_);
lean_ctor_set(v___x_2020_, 1, v_currRecDepth_1994_);
lean_ctor_set(v___x_2020_, 2, v_ref_2019_);
lean_ctor_set_uint16(v___x_2020_, sizeof(void*)*3, v_optionFlags_1996_);
lean_ctor_set_uint8(v___x_2020_, sizeof(void*)*3 + 2, v_suppressElabErrors_1997_);
lean_ctor_set_uint8(v___x_2020_, sizeof(void*)*3 + 3, v_checkDeprecated_1998_);
lean_ctor_set_uint8(v___x_2020_, sizeof(void*)*3 + 4, v_isRecordingDeps_1999_);
v___x_2021_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v___x_2018_, v___x_2020_, v_a_1951_);
lean_dec_ref_known(v___x_2020_, 3);
if (lean_obj_tag(v___x_2021_) == 0)
{
lean_object* v_a_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; 
v_a_2022_ = lean_ctor_get(v___x_2021_, 0);
lean_inc(v_a_2022_);
lean_dec_ref_known(v___x_2021_, 1);
v___x_2023_ = l_Lean_Syntax_eraseQuoteMacroScopes(v_a_2022_);
lean_inc(v_stx_1949_);
v___x_2024_ = l_Lean_Elab_DeprecatedSyntax_formatReplacement(v___x_2014_, v_stx_1949_, v___x_2023_, v_val_1990_, v_a_1950_, v_a_1951_);
if (lean_obj_tag(v___x_2024_) == 0)
{
lean_object* v_a_2025_; lean_object* v___x_2026_; lean_object* v___x_2028_; 
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_a_2025_);
lean_dec_ref_known(v___x_2024_, 1);
v___x_2026_ = lean_obj_once(&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2, &l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2_once, _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2);
if (v_isShared_1993_ == 0)
{
lean_ctor_set(v___x_1992_, 0, v_a_2025_);
v___x_2028_ = v___x_1992_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_a_2025_);
v___x_2028_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; uint8_t v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2036_; 
v___x_2029_ = lean_box(0);
v___x_2030_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2028_);
lean_ctor_set(v___x_2030_, 1, v___x_2029_);
lean_ctor_set(v___x_2030_, 2, v___x_2029_);
lean_ctor_set(v___x_2030_, 3, v___x_2029_);
lean_ctor_set(v___x_2030_, 4, v___x_2029_);
lean_ctor_set(v___x_2030_, 5, v___x_2029_);
v___x_2031_ = 0;
v___x_2032_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2032_, 0, v___x_2030_);
lean_ctor_set(v___x_2032_, 1, v___x_2012_);
lean_ctor_set(v___x_2032_, 2, v___x_2012_);
lean_ctor_set_uint8(v___x_2032_, sizeof(void*)*3, v___x_2031_);
v___x_2033_ = lean_mk_empty_array_with_capacity(v___x_1982_);
v___x_2034_ = lean_array_push(v___x_2033_, v___x_2032_);
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 0, v_stx_1949_);
v___x_2036_ = v___x_2004_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v_stx_1949_);
v___x_2036_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
lean_object* v___x_2037_; 
v___x_2037_ = l_Lean_MessageData_hint(v___x_2026_, v___x_2034_, v___x_2036_, v___x_2029_, v___x_1968_, v_a_1950_, v_a_1951_);
lean_dec_ref(v___x_2034_);
if (lean_obj_tag(v___x_2037_) == 0)
{
return v___x_2037_;
}
else
{
lean_object* v_a_2038_; 
v_a_2038_ = lean_ctor_get(v___x_2037_, 0);
lean_inc(v_a_2038_);
v___y_1954_ = v___x_2037_;
v_a_1955_ = v_a_2038_;
goto v___jp_1953_;
}
}
}
}
else
{
lean_object* v_a_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2048_; 
lean_del_object(v___x_2004_);
lean_del_object(v___x_1992_);
lean_dec(v_stx_1949_);
v_a_2041_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2043_ = v___x_2024_;
v_isShared_2044_ = v_isSharedCheck_2048_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_a_2041_);
lean_dec(v___x_2024_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2048_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2046_; 
lean_inc(v_a_2041_);
if (v_isShared_2044_ == 0)
{
v___x_2046_ = v___x_2043_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_a_2041_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
v___y_1954_ = v___x_2046_;
v_a_1955_ = v_a_2041_;
goto v___jp_1953_;
}
}
}
}
else
{
lean_object* v_a_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2056_; 
lean_dec(v___x_2014_);
lean_del_object(v___x_2004_);
lean_del_object(v___x_1992_);
lean_dec(v_val_1990_);
lean_dec(v_stx_1949_);
v_a_2049_ = lean_ctor_get(v___x_2021_, 0);
v_isSharedCheck_2056_ = !lean_is_exclusive(v___x_2021_);
if (v_isSharedCheck_2056_ == 0)
{
v___x_2051_ = v___x_2021_;
v_isShared_2052_ = v_isSharedCheck_2056_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_a_2049_);
lean_dec(v___x_2021_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2056_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2054_; 
lean_inc(v_a_2049_);
if (v_isShared_2052_ == 0)
{
v___x_2054_ = v___x_2051_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v_a_2049_);
v___x_2054_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
v___y_1954_ = v___x_2054_;
v_a_1955_ = v_a_2049_;
goto v___jp_1953_;
}
}
}
}
else
{
lean_object* v_a_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2064_; 
lean_dec(v___x_2014_);
lean_del_object(v___x_2004_);
lean_del_object(v___x_1992_);
lean_dec(v_val_1990_);
lean_dec(v_stx_1949_);
v_a_2057_ = lean_ctor_get(v___x_2015_, 0);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___x_2015_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2059_ = v___x_2015_;
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_a_2057_);
lean_dec(v___x_2015_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2062_; 
lean_inc(v_a_2057_);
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
v___y_1954_ = v___x_2062_;
v_a_1955_ = v_a_2057_;
goto v___jp_1953_;
}
}
}
}
else
{
lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2072_; 
lean_del_object(v___x_2004_);
lean_del_object(v___x_1992_);
lean_dec(v_val_1990_);
lean_dec_ref(v___x_1980_);
lean_dec(v_val_1976_);
lean_dec(v_stx_1949_);
v_isSharedCheck_2072_ = !lean_is_exclusive(v___x_2012_);
if (v_isSharedCheck_2072_ == 0)
{
lean_object* v_unused_2073_; 
v_unused_2073_ = lean_ctor_get(v___x_2012_, 0);
lean_dec(v_unused_2073_);
v___x_2066_ = v___x_2012_;
v_isShared_2067_ = v_isSharedCheck_2072_;
goto v_resetjp_2065_;
}
else
{
lean_dec(v___x_2012_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2072_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2068_; lean_object* v___x_2070_; 
v___x_2068_ = l_Lean_MessageData_nil;
if (v_isShared_2067_ == 0)
{
lean_ctor_set_tag(v___x_2066_, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2068_);
v___x_2070_ = v___x_2066_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v___x_2068_);
v___x_2070_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
return v___x_2070_;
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
lean_object* v___x_2076_; lean_object* v___x_2078_; 
lean_dec(v___x_1988_);
lean_dec_ref(v___x_1980_);
lean_dec(v_val_1976_);
lean_dec(v_stx_1949_);
v___x_2076_ = l_Lean_MessageData_nil;
if (v_isShared_1979_ == 0)
{
lean_ctor_set_tag(v___x_1978_, 0);
lean_ctor_set(v___x_1978_, 0, v___x_2076_);
v___x_2078_ = v___x_1978_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2076_);
v___x_2078_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
return v___x_2078_;
}
}
}
}
}
else
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
lean_dec(v___x_1975_);
lean_dec(v___x_1974_);
lean_dec_ref(v_env_1963_);
lean_dec(v_stx_1949_);
v___x_2081_ = l_Lean_MessageData_nil;
v___x_2082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
return v___x_2082_;
}
v___jp_1953_:
{
uint8_t v___x_1956_; 
v___x_1956_ = l_Lean_Exception_isInterrupt(v_a_1955_);
lean_dec_ref(v_a_1955_);
if (v___x_1956_ == 0)
{
lean_object* v___x_1957_; lean_object* v___x_1958_; 
lean_dec_ref(v___y_1954_);
v___x_1957_ = l_Lean_MessageData_nil;
v___x_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
return v___x_1958_;
}
else
{
return v___y_1954_;
}
}
v___jp_1960_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
v___x_1961_ = l_Lean_MessageData_nil;
v___x_1962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
return v___x_1962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___boxed(lean_object* v_stx_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v_res_2087_; 
v_res_2087_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2083_, v_a_2084_, v_a_2085_);
lean_dec(v_a_2085_);
lean_dec_ref(v_a_2084_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(lean_object* v_00_u03b1_2088_, lean_object* v_x_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_){
_start:
{
lean_object* v___x_2092_; 
v___x_2092_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v_x_2089_, v___y_2091_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2093_, lean_object* v_x_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(v_00_u03b1_2093_, v_x_2094_, v___y_2095_, v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec_ref(v_x_2094_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(lean_object* v_00_u03b1_2098_, lean_object* v_ref_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_){
_start:
{
lean_object* v___x_2103_; 
v___x_2103_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_ref_2099_);
return v___x_2103_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___boxed(lean_object* v_00_u03b1_2104_, lean_object* v_ref_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(v_00_u03b1_2104_, v_ref_2105_, v___y_2106_, v___y_2107_);
lean_dec(v___y_2107_);
lean_dec_ref(v___y_2106_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(lean_object* v_00_u03b1_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_){
_start:
{
lean_object* v___x_2114_; 
v___x_2114_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
return v___x_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___boxed(lean_object* v_00_u03b1_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
lean_object* v_res_2119_; 
v_res_2119_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(v_00_u03b1_2115_, v___y_2116_, v___y_2117_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
return v_res_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(lean_object* v_00_u03b1_2120_, lean_object* v_x_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_){
_start:
{
lean_object* v___x_2125_; 
v___x_2125_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v_x_2121_, v___y_2122_, v___y_2123_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___boxed(lean_object* v_00_u03b1_2126_, lean_object* v_x_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_){
_start:
{
lean_object* v_res_2131_; 
v_res_2131_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(v_00_u03b1_2126_, v_x_2127_, v___y_2128_, v___y_2129_);
lean_dec(v___y_2129_);
lean_dec_ref(v___y_2128_);
return v_res_2131_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(lean_object* v_as_2132_, lean_object* v_as_x27_2133_, lean_object* v_b_2134_, lean_object* v_a_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
lean_object* v___x_2139_; 
v___x_2139_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_as_x27_2133_, v_b_2134_, v___y_2136_, v___y_2137_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___boxed(lean_object* v_as_2140_, lean_object* v_as_x27_2141_, lean_object* v_b_2142_, lean_object* v_a_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
lean_object* v_res_2147_; 
v_res_2147_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(v_as_2140_, v_as_x27_2141_, v_b_2142_, v_a_2143_, v___y_2144_, v___y_2145_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v_as_x27_2141_);
lean_dec(v_as_2140_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(lean_object* v_00_u03b1_2148_, lean_object* v_ref_2149_, lean_object* v_msg_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
lean_object* v___x_2154_; 
v___x_2154_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_ref_2149_, v_msg_2150_, v___y_2151_, v___y_2152_);
return v___x_2154_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___boxed(lean_object* v_00_u03b1_2155_, lean_object* v_ref_2156_, lean_object* v_msg_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(v_00_u03b1_2155_, v_ref_2156_, v_msg_2157_, v___y_2158_, v___y_2159_);
lean_dec(v___y_2159_);
lean_dec_ref(v___y_2158_);
lean_dec(v_ref_2156_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_2162_, lean_object* v_m_2163_, lean_object* v_a_2164_){
_start:
{
lean_object* v___x_2165_; 
v___x_2165_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v_m_2163_, v_a_2164_);
return v___x_2165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2166_, lean_object* v_m_2167_, lean_object* v_a_2168_){
_start:
{
lean_object* v_res_2169_; 
v_res_2169_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(v_00_u03b2_2166_, v_m_2167_, v_a_2168_);
lean_dec(v_a_2168_);
lean_dec_ref(v_m_2167_);
return v_res_2169_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_2170_, lean_object* v_x_2171_, lean_object* v_x_2172_){
_start:
{
uint8_t v___x_2173_; 
v___x_2173_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v_x_2171_, v_x_2172_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_2174_, lean_object* v_x_2175_, lean_object* v_x_2176_){
_start:
{
uint8_t v_res_2177_; lean_object* v_r_2178_; 
v_res_2177_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(v_00_u03b2_2174_, v_x_2175_, v_x_2176_);
lean_dec_ref(v_x_2176_);
lean_dec_ref(v_x_2175_);
v_r_2178_ = lean_box(v_res_2177_);
return v_r_2178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(lean_object* v_00_u03b2_2179_, lean_object* v_a_2180_, lean_object* v_x_2181_){
_start:
{
lean_object* v___x_2182_; 
v___x_2182_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_2180_, v_x_2181_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2183_, lean_object* v_a_2184_, lean_object* v_x_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(v_00_u03b2_2183_, v_a_2184_, v_x_2185_);
lean_dec(v_x_2185_);
lean_dec(v_a_2184_);
return v_res_2186_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_2187_, lean_object* v_x_2188_, size_t v_x_2189_, lean_object* v_x_2190_){
_start:
{
uint8_t v___x_2191_; 
v___x_2191_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_2188_, v_x_2189_, v_x_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2192_, lean_object* v_x_2193_, lean_object* v_x_2194_, lean_object* v_x_2195_){
_start:
{
size_t v_x_11711__boxed_2196_; uint8_t v_res_2197_; lean_object* v_r_2198_; 
v_x_11711__boxed_2196_ = lean_unbox_usize(v_x_2194_);
lean_dec(v_x_2194_);
v_res_2197_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(v_00_u03b2_2192_, v_x_2193_, v_x_11711__boxed_2196_, v_x_2195_);
lean_dec_ref(v_x_2195_);
lean_dec_ref(v_x_2193_);
v_r_2198_ = lean_box(v_res_2197_);
return v_r_2198_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(lean_object* v_00_u03b2_2199_, lean_object* v_keys_2200_, lean_object* v_vals_2201_, lean_object* v_heq_2202_, lean_object* v_i_2203_, lean_object* v_k_2204_){
_start:
{
uint8_t v___x_2205_; 
v___x_2205_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_keys_2200_, v_i_2203_, v_k_2204_);
return v___x_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___boxed(lean_object* v_00_u03b2_2206_, lean_object* v_keys_2207_, lean_object* v_vals_2208_, lean_object* v_heq_2209_, lean_object* v_i_2210_, lean_object* v_k_2211_){
_start:
{
uint8_t v_res_2212_; lean_object* v_r_2213_; 
v_res_2212_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(v_00_u03b2_2206_, v_keys_2207_, v_vals_2208_, v_heq_2209_, v_i_2210_, v_k_2211_);
lean_dec_ref(v_k_2211_);
lean_dec_ref(v_vals_2208_);
lean_dec_ref(v_keys_2207_);
v_r_2213_ = lean_box(v_res_2212_);
return v_r_2213_;
}
}
static lean_object* _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0));
v___x_2216_ = l_Lean_stringToMessageData(v___x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(lean_object* v_entry_2217_){
_start:
{
lean_object* v_text_x3f_2218_; 
v_text_x3f_2218_ = lean_ctor_get(v_entry_2217_, 1);
lean_inc(v_text_x3f_2218_);
lean_dec_ref(v_entry_2217_);
if (lean_obj_tag(v_text_x3f_2218_) == 0)
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
return v___x_2219_;
}
else
{
lean_object* v_val_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v_val_2220_ = lean_ctor_get(v_text_x3f_2218_, 0);
lean_inc(v_val_2220_);
lean_dec_ref_known(v_text_x3f_2218_, 1);
v___x_2221_ = lean_obj_once(&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1, &l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1_once, _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1);
v___x_2222_ = l_Lean_stringToMessageData(v_val_2220_);
v___x_2223_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2223_, 0, v___x_2221_);
lean_ctor_set(v___x_2223_, 1, v___x_2222_);
return v___x_2223_;
}
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2224_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_2225_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2224_);
return v___x_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(lean_object* v_o_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v___x_2229_; lean_object* v_env_2230_; lean_object* v___x_2231_; lean_object* v_toEnvExtension_2232_; lean_object* v_asyncMode_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v_state_2238_; lean_object* v_merged_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2247_; 
v___x_2229_ = lean_st_ref_get(v___y_2227_);
v_env_2230_ = lean_ctor_get(v___x_2229_, 0);
lean_inc_ref(v_env_2230_);
lean_dec(v___x_2229_);
v___x_2231_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_2232_ = lean_ctor_get(v___x_2231_, 0);
v_asyncMode_2233_ = lean_ctor_get(v_toEnvExtension_2232_, 2);
v___x_2234_ = lean_box(0);
v___x_2235_ = 0;
v___x_2236_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0);
v___x_2237_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2236_, v_toEnvExtension_2232_, v_env_2230_, v_asyncMode_2233_, v___x_2234_, v___x_2235_);
lean_dec_ref(v_env_2230_);
v_state_2238_ = lean_ctor_get(v___x_2237_, 1);
lean_inc(v_state_2238_);
lean_dec(v___x_2237_);
v_merged_2239_ = lean_ctor_get(v_state_2238_, 0);
v_isSharedCheck_2247_ = !lean_is_exclusive(v_state_2238_);
if (v_isSharedCheck_2247_ == 0)
{
lean_object* v_unused_2248_; 
v_unused_2248_ = lean_ctor_get(v_state_2238_, 1);
lean_dec(v_unused_2248_);
v___x_2241_ = v_state_2238_;
v_isShared_2242_ = v_isSharedCheck_2247_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_merged_2239_);
lean_dec(v_state_2238_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2247_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 1, v_merged_2239_);
lean_ctor_set(v___x_2241_, 0, v_o_2226_);
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v_o_2226_);
lean_ctor_set(v_reuseFailAlloc_2246_, 1, v_merged_2239_);
v___x_2244_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
lean_object* v___x_2245_; 
v___x_2245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2244_);
return v___x_2245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___boxed(lean_object* v_o_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_res_2252_; 
v_res_2252_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v_o_2249_, v___y_2250_);
lean_dec(v___y_2250_);
return v_res_2252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; 
v___x_2256_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2253_);
v___x_2257_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v___x_2256_, v___y_2254_);
return v___x_2257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0___boxed(lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
lean_object* v_res_2261_; 
v_res_2261_ = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v___y_2258_, v___y_2259_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
return v_res_2261_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(uint8_t v_suppressElabErrors_2268_, lean_object* v_x_2269_){
_start:
{
if (lean_obj_tag(v_x_2269_) == 1)
{
lean_object* v_pre_2270_; 
v_pre_2270_ = lean_ctor_get(v_x_2269_, 0);
switch(lean_obj_tag(v_pre_2270_))
{
case 1:
{
lean_object* v_pre_2271_; 
v_pre_2271_ = lean_ctor_get(v_pre_2270_, 0);
switch(lean_obj_tag(v_pre_2271_))
{
case 0:
{
lean_object* v_str_2272_; lean_object* v_str_2273_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v_str_2272_ = lean_ctor_get(v_x_2269_, 1);
v_str_2273_ = lean_ctor_get(v_pre_2270_, 1);
v___x_2274_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_));
v___x_2275_ = lean_string_dec_eq(v_str_2273_, v___x_2274_);
if (v___x_2275_ == 0)
{
lean_object* v___x_2276_; uint8_t v___x_2277_; 
v___x_2276_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__0));
v___x_2277_ = lean_string_dec_eq(v_str_2273_, v___x_2276_);
if (v___x_2277_ == 0)
{
return v___x_2277_;
}
else
{
lean_object* v___x_2278_; uint8_t v___x_2279_; 
v___x_2278_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__1));
v___x_2279_ = lean_string_dec_eq(v_str_2272_, v___x_2278_);
if (v___x_2279_ == 0)
{
return v___x_2279_;
}
else
{
return v_suppressElabErrors_2268_;
}
}
}
else
{
lean_object* v___x_2280_; uint8_t v___x_2281_; 
v___x_2280_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__2));
v___x_2281_ = lean_string_dec_eq(v_str_2272_, v___x_2280_);
if (v___x_2281_ == 0)
{
return v___x_2281_;
}
else
{
return v_suppressElabErrors_2268_;
}
}
}
case 1:
{
lean_object* v_pre_2282_; 
v_pre_2282_ = lean_ctor_get(v_pre_2271_, 0);
if (lean_obj_tag(v_pre_2282_) == 0)
{
lean_object* v_str_2283_; lean_object* v_str_2284_; lean_object* v_str_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v_str_2283_ = lean_ctor_get(v_x_2269_, 1);
v_str_2284_ = lean_ctor_get(v_pre_2270_, 1);
v_str_2285_ = lean_ctor_get(v_pre_2271_, 1);
v___x_2286_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__3));
v___x_2287_ = lean_string_dec_eq(v_str_2285_, v___x_2286_);
if (v___x_2287_ == 0)
{
return v___x_2287_;
}
else
{
lean_object* v___x_2288_; uint8_t v___x_2289_; 
v___x_2288_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__4));
v___x_2289_ = lean_string_dec_eq(v_str_2284_, v___x_2288_);
if (v___x_2289_ == 0)
{
return v___x_2289_;
}
else
{
lean_object* v___x_2290_; uint8_t v___x_2291_; 
v___x_2290_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__5));
v___x_2291_ = lean_string_dec_eq(v_str_2283_, v___x_2290_);
if (v___x_2291_ == 0)
{
return v___x_2291_;
}
else
{
return v_suppressElabErrors_2268_;
}
}
}
}
else
{
uint8_t v___x_2292_; 
v___x_2292_ = 0;
return v___x_2292_;
}
}
default: 
{
uint8_t v___x_2293_; 
v___x_2293_ = 0;
return v___x_2293_;
}
}
}
case 0:
{
lean_object* v_str_2294_; lean_object* v___x_2295_; uint8_t v___x_2296_; 
v_str_2294_ = lean_ctor_get(v_x_2269_, 1);
v___x_2295_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0));
v___x_2296_ = lean_string_dec_eq(v_str_2294_, v___x_2295_);
if (v___x_2296_ == 0)
{
return v___x_2296_;
}
else
{
return v_suppressElabErrors_2268_;
}
}
default: 
{
uint8_t v___x_2297_; 
v___x_2297_ = 0;
return v___x_2297_;
}
}
}
else
{
uint8_t v___x_2298_; 
v___x_2298_ = 0;
return v___x_2298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed(lean_object* v_suppressElabErrors_2299_, lean_object* v_x_2300_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2301_; uint8_t v_res_2302_; lean_object* v_r_2303_; 
v_suppressElabErrors_boxed_2301_ = lean_unbox(v_suppressElabErrors_2299_);
v_res_2302_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(v_suppressElabErrors_boxed_2301_, v_x_2300_);
lean_dec(v_x_2300_);
v_r_2303_ = lean_box(v_res_2302_);
return v_r_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(lean_object* v_ref_2304_, lean_object* v_msgData_2305_, uint8_t v_severity_2306_, uint8_t v_isSilent_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; uint8_t v___y_2315_; lean_object* v___y_2316_; uint8_t v___y_2317_; lean_object* v___y_2318_; lean_object* v_toCold_2319_; lean_object* v___y_2320_; lean_object* v___y_2349_; lean_object* v___y_2350_; uint8_t v___y_2351_; lean_object* v___y_2352_; uint8_t v___y_2353_; uint8_t v___y_2354_; lean_object* v___y_2355_; lean_object* v___y_2356_; uint8_t v___y_2376_; lean_object* v___y_2377_; lean_object* v___y_2378_; lean_object* v___y_2379_; uint8_t v___y_2380_; uint8_t v___y_2381_; lean_object* v___y_2382_; uint8_t v___y_2386_; uint8_t v___y_2387_; uint8_t v___x_2397_; uint8_t v___y_2399_; uint8_t v___x_2405_; 
v___x_2397_ = 2;
v___x_2405_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2306_, v___x_2397_);
if (v___x_2405_ == 0)
{
v___y_2399_ = v___x_2405_;
goto v___jp_2398_;
}
else
{
uint8_t v___x_2406_; 
lean_inc_ref(v_msgData_2305_);
v___x_2406_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2305_);
if (v___x_2406_ == 0)
{
v___y_2399_ = v___x_2406_;
goto v___jp_2398_;
}
else
{
lean_object* v___x_2407_; lean_object* v___x_2408_; 
lean_dec_ref(v_msgData_2305_);
v___x_2407_ = lean_box(0);
v___x_2408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2407_);
return v___x_2408_;
}
}
v___jp_2311_:
{
lean_object* v_currNamespace_2321_; lean_object* v_openDecls_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v_env_2327_; lean_object* v_nextMacroScope_2328_; lean_object* v_ngen_2329_; lean_object* v_auxDeclNGen_2330_; lean_object* v_traceState_2331_; lean_object* v_cache_2332_; lean_object* v_recordedDeps_2333_; lean_object* v_messages_2334_; lean_object* v_infoState_2335_; lean_object* v_snapshotTasks_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2347_; 
v_currNamespace_2321_ = lean_ctor_get(v_toCold_2319_, 4);
v_openDecls_2322_ = lean_ctor_get(v_toCold_2319_, 5);
lean_inc(v_openDecls_2322_);
lean_inc(v_currNamespace_2321_);
v___x_2323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2323_, 0, v_currNamespace_2321_);
lean_ctor_set(v___x_2323_, 1, v_openDecls_2322_);
v___x_2324_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2324_, 0, v___x_2323_);
lean_ctor_set(v___x_2324_, 1, v___y_2318_);
lean_inc_ref(v___y_2312_);
lean_inc_ref(v___y_2314_);
v___x_2325_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2325_, 0, v___y_2314_);
lean_ctor_set(v___x_2325_, 1, v___y_2313_);
lean_ctor_set(v___x_2325_, 2, v___y_2316_);
lean_ctor_set(v___x_2325_, 3, v___y_2312_);
lean_ctor_set(v___x_2325_, 4, v___x_2324_);
lean_ctor_set_uint8(v___x_2325_, sizeof(void*)*5, v___y_2315_);
lean_ctor_set_uint8(v___x_2325_, sizeof(void*)*5 + 1, v___y_2317_);
lean_ctor_set_uint8(v___x_2325_, sizeof(void*)*5 + 2, v_isSilent_2307_);
v___x_2326_ = lean_st_ref_take(v___y_2320_);
v_env_2327_ = lean_ctor_get(v___x_2326_, 0);
v_nextMacroScope_2328_ = lean_ctor_get(v___x_2326_, 1);
v_ngen_2329_ = lean_ctor_get(v___x_2326_, 2);
v_auxDeclNGen_2330_ = lean_ctor_get(v___x_2326_, 3);
v_traceState_2331_ = lean_ctor_get(v___x_2326_, 4);
v_cache_2332_ = lean_ctor_get(v___x_2326_, 5);
v_recordedDeps_2333_ = lean_ctor_get(v___x_2326_, 6);
v_messages_2334_ = lean_ctor_get(v___x_2326_, 7);
v_infoState_2335_ = lean_ctor_get(v___x_2326_, 8);
v_snapshotTasks_2336_ = lean_ctor_get(v___x_2326_, 9);
v_isSharedCheck_2347_ = !lean_is_exclusive(v___x_2326_);
if (v_isSharedCheck_2347_ == 0)
{
v___x_2338_ = v___x_2326_;
v_isShared_2339_ = v_isSharedCheck_2347_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_snapshotTasks_2336_);
lean_inc(v_infoState_2335_);
lean_inc(v_messages_2334_);
lean_inc(v_recordedDeps_2333_);
lean_inc(v_cache_2332_);
lean_inc(v_traceState_2331_);
lean_inc(v_auxDeclNGen_2330_);
lean_inc(v_ngen_2329_);
lean_inc(v_nextMacroScope_2328_);
lean_inc(v_env_2327_);
lean_dec(v___x_2326_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2347_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2340_ = lean_box(0);
v___x_2341_ = l_Lean_MessageLog_add(v___x_2325_, v_messages_2334_);
if (v_isShared_2339_ == 0)
{
lean_ctor_set(v___x_2338_, 7, v___x_2341_);
v___x_2343_ = v___x_2338_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2346_; 
v_reuseFailAlloc_2346_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2346_, 0, v_env_2327_);
lean_ctor_set(v_reuseFailAlloc_2346_, 1, v_nextMacroScope_2328_);
lean_ctor_set(v_reuseFailAlloc_2346_, 2, v_ngen_2329_);
lean_ctor_set(v_reuseFailAlloc_2346_, 3, v_auxDeclNGen_2330_);
lean_ctor_set(v_reuseFailAlloc_2346_, 4, v_traceState_2331_);
lean_ctor_set(v_reuseFailAlloc_2346_, 5, v_cache_2332_);
lean_ctor_set(v_reuseFailAlloc_2346_, 6, v_recordedDeps_2333_);
lean_ctor_set(v_reuseFailAlloc_2346_, 7, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2346_, 8, v_infoState_2335_);
lean_ctor_set(v_reuseFailAlloc_2346_, 9, v_snapshotTasks_2336_);
v___x_2343_ = v_reuseFailAlloc_2346_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2344_ = lean_st_ref_put(v___y_2320_, v___x_2343_);
v___x_2345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2340_);
return v___x_2345_;
}
}
}
v___jp_2348_:
{
lean_object* v_fileName_2357_; lean_object* v_fileMap_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v_a_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2374_; 
v_fileName_2357_ = lean_ctor_get(v___y_2355_, 0);
v_fileMap_2358_ = lean_ctor_get(v___y_2355_, 1);
v___x_2359_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2305_);
v___x_2360_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v___x_2359_, v___y_2308_, v___y_2309_);
v_a_2361_ = lean_ctor_get(v___x_2360_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v___x_2360_);
if (v_isSharedCheck_2374_ == 0)
{
v___x_2363_ = v___x_2360_;
v_isShared_2364_ = v_isSharedCheck_2374_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_a_2361_);
lean_dec(v___x_2360_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2374_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_inc_ref_n(v_fileMap_2358_, 2);
v___x_2365_ = l_Lean_FileMap_toPosition(v_fileMap_2358_, v___y_2352_);
lean_dec(v___y_2352_);
v___x_2366_ = l_Lean_FileMap_toPosition(v_fileMap_2358_, v___y_2356_);
lean_dec(v___y_2356_);
v___x_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
v___x_2368_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
if (v___y_2351_ == 0)
{
lean_del_object(v___x_2363_);
lean_dec_ref(v___y_2349_);
v___y_2312_ = v___x_2368_;
v___y_2313_ = v___x_2365_;
v___y_2314_ = v_fileName_2357_;
v___y_2315_ = v___y_2353_;
v___y_2316_ = v___x_2367_;
v___y_2317_ = v___y_2354_;
v___y_2318_ = v_a_2361_;
v_toCold_2319_ = v___y_2350_;
v___y_2320_ = v___y_2309_;
goto v___jp_2311_;
}
else
{
uint8_t v___x_2369_; 
lean_inc(v_a_2361_);
v___x_2369_ = l_Lean_MessageData_hasTag(v___y_2349_, v_a_2361_);
if (v___x_2369_ == 0)
{
lean_object* v___x_2370_; lean_object* v___x_2372_; 
lean_dec_ref_known(v___x_2367_, 1);
lean_dec_ref(v___x_2365_);
lean_dec(v_a_2361_);
v___x_2370_ = lean_box(0);
if (v_isShared_2364_ == 0)
{
lean_ctor_set(v___x_2363_, 0, v___x_2370_);
v___x_2372_ = v___x_2363_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2370_);
v___x_2372_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
return v___x_2372_;
}
}
else
{
lean_del_object(v___x_2363_);
v___y_2312_ = v___x_2368_;
v___y_2313_ = v___x_2365_;
v___y_2314_ = v_fileName_2357_;
v___y_2315_ = v___y_2353_;
v___y_2316_ = v___x_2367_;
v___y_2317_ = v___y_2354_;
v___y_2318_ = v_a_2361_;
v_toCold_2319_ = v___y_2350_;
v___y_2320_ = v___y_2309_;
goto v___jp_2311_;
}
}
}
}
v___jp_2375_:
{
lean_object* v___x_2383_; 
v___x_2383_ = l_Lean_Syntax_getTailPos_x3f(v___y_2379_, v___y_2380_);
lean_dec(v___y_2379_);
if (lean_obj_tag(v___x_2383_) == 0)
{
lean_inc(v___y_2382_);
v___y_2349_ = v___y_2377_;
v___y_2350_ = v___y_2378_;
v___y_2351_ = v___y_2376_;
v___y_2352_ = v___y_2382_;
v___y_2353_ = v___y_2380_;
v___y_2354_ = v___y_2381_;
v___y_2355_ = v___y_2378_;
v___y_2356_ = v___y_2382_;
goto v___jp_2348_;
}
else
{
lean_object* v_val_2384_; 
v_val_2384_ = lean_ctor_get(v___x_2383_, 0);
lean_inc(v_val_2384_);
lean_dec_ref_known(v___x_2383_, 1);
v___y_2349_ = v___y_2377_;
v___y_2350_ = v___y_2378_;
v___y_2351_ = v___y_2376_;
v___y_2352_ = v___y_2382_;
v___y_2353_ = v___y_2380_;
v___y_2354_ = v___y_2381_;
v___y_2355_ = v___y_2378_;
v___y_2356_ = v_val_2384_;
goto v___jp_2348_;
}
}
v___jp_2385_:
{
lean_object* v_toCold_2388_; lean_object* v_ref_2389_; uint8_t v_suppressElabErrors_2390_; lean_object* v___x_2391_; lean_object* v___f_2392_; lean_object* v_ref_2393_; lean_object* v___x_2394_; 
v_toCold_2388_ = lean_ctor_get(v___y_2308_, 0);
v_ref_2389_ = lean_ctor_get(v___y_2308_, 2);
v_suppressElabErrors_2390_ = lean_ctor_get_uint8(v___y_2308_, sizeof(void*)*3 + 2);
v___x_2391_ = lean_box(v_suppressElabErrors_2390_);
v___f_2392_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2392_, 0, v___x_2391_);
v_ref_2393_ = l_Lean_replaceRef(v_ref_2304_, v_ref_2389_);
v___x_2394_ = l_Lean_Syntax_getPos_x3f(v_ref_2393_, v___y_2386_);
if (lean_obj_tag(v___x_2394_) == 0)
{
lean_object* v___x_2395_; 
v___x_2395_ = lean_unsigned_to_nat(0u);
v___y_2376_ = v_suppressElabErrors_2390_;
v___y_2377_ = v___f_2392_;
v___y_2378_ = v_toCold_2388_;
v___y_2379_ = v_ref_2393_;
v___y_2380_ = v___y_2386_;
v___y_2381_ = v___y_2387_;
v___y_2382_ = v___x_2395_;
goto v___jp_2375_;
}
else
{
lean_object* v_val_2396_; 
v_val_2396_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_val_2396_);
lean_dec_ref_known(v___x_2394_, 1);
v___y_2376_ = v_suppressElabErrors_2390_;
v___y_2377_ = v___f_2392_;
v___y_2378_ = v_toCold_2388_;
v___y_2379_ = v_ref_2393_;
v___y_2380_ = v___y_2386_;
v___y_2381_ = v___y_2387_;
v___y_2382_ = v_val_2396_;
goto v___jp_2375_;
}
}
v___jp_2398_:
{
uint8_t v___x_2400_; uint8_t v___x_2401_; 
v___x_2400_ = 1;
v___x_2401_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2306_, v___x_2400_);
if (v___x_2401_ == 0)
{
v___y_2386_ = v___y_2399_;
v___y_2387_ = v_severity_2306_;
goto v___jp_2385_;
}
else
{
lean_object* v___x_2402_; lean_object* v___x_2403_; uint8_t v___x_2404_; 
v___x_2402_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2308_);
v___x_2403_ = l_Lean_warningAsError;
v___x_2404_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v___x_2402_, v___x_2403_);
lean_dec_ref(v___x_2402_);
if (v___x_2404_ == 0)
{
v___y_2386_ = v___y_2399_;
v___y_2387_ = v_severity_2306_;
goto v___jp_2385_;
}
else
{
v___y_2386_ = v___y_2399_;
v___y_2387_ = v___x_2397_;
goto v___jp_2385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___boxed(lean_object* v_ref_2409_, lean_object* v_msgData_2410_, lean_object* v_severity_2411_, lean_object* v_isSilent_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
uint8_t v_severity_boxed_2416_; uint8_t v_isSilent_boxed_2417_; lean_object* v_res_2418_; 
v_severity_boxed_2416_ = lean_unbox(v_severity_2411_);
v_isSilent_boxed_2417_ = lean_unbox(v_isSilent_2412_);
v_res_2418_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(v_ref_2409_, v_msgData_2410_, v_severity_boxed_2416_, v_isSilent_boxed_2417_, v___y_2413_, v___y_2414_);
lean_dec(v___y_2414_);
lean_dec_ref(v___y_2413_);
lean_dec(v_ref_2409_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(lean_object* v_ref_2419_, lean_object* v_msgData_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_){
_start:
{
uint8_t v___x_2424_; uint8_t v___x_2425_; lean_object* v___x_2426_; 
v___x_2424_ = 1;
v___x_2425_ = 0;
v___x_2426_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(v_ref_2419_, v_msgData_2420_, v___x_2424_, v___x_2425_, v___y_2421_, v___y_2422_);
return v___x_2426_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2___boxed(lean_object* v_ref_2427_, lean_object* v_msgData_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_){
_start:
{
lean_object* v_res_2432_; 
v_res_2432_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(v_ref_2427_, v_msgData_2428_, v___y_2429_, v___y_2430_);
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec(v_ref_2427_);
return v_res_2432_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1(void){
_start:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2434_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0));
v___x_2435_ = l_Lean_stringToMessageData(v___x_2434_);
return v___x_2435_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3(void){
_start:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; 
v___x_2437_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2));
v___x_2438_ = l_Lean_stringToMessageData(v___x_2437_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(lean_object* v_linterOption_2439_, lean_object* v_stx_2440_, lean_object* v_msg_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_){
_start:
{
lean_object* v_name_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2463_; 
v_name_2445_ = lean_ctor_get(v_linterOption_2439_, 0);
v_isSharedCheck_2463_ = !lean_is_exclusive(v_linterOption_2439_);
if (v_isSharedCheck_2463_ == 0)
{
lean_object* v_unused_2464_; 
v_unused_2464_ = lean_ctor_get(v_linterOption_2439_, 1);
lean_dec(v_unused_2464_);
v___x_2447_ = v_linterOption_2439_;
v_isShared_2448_ = v_isSharedCheck_2463_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_name_2445_);
lean_dec(v_linterOption_2439_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2463_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2449_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1, &l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1);
lean_inc(v_name_2445_);
v___x_2450_ = l_Lean_MessageData_ofName(v_name_2445_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set_tag(v___x_2447_, 7);
lean_ctor_set(v___x_2447_, 1, v___x_2450_);
lean_ctor_set(v___x_2447_, 0, v___x_2449_);
v___x_2452_ = v___x_2447_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2462_, 1, v___x_2450_);
v___x_2452_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v_disable_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2453_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3, &l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3);
v___x_2454_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2454_, 0, v___x_2452_);
lean_ctor_set(v___x_2454_, 1, v___x_2453_);
v_disable_2455_ = l_Lean_MessageData_note(v___x_2454_);
v___x_2456_ = l_Lean_Linter_linterMessageTag;
v___x_2457_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2457_, 0, v_msg_2441_);
lean_ctor_set(v___x_2457_, 1, v_disable_2455_);
v___x_2458_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___x_2456_);
lean_ctor_set(v___x_2458_, 1, v___x_2457_);
v___x_2459_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2459_, 0, v_name_2445_);
lean_ctor_set(v___x_2459_, 1, v___x_2458_);
lean_inc(v_stx_2440_);
v___x_2460_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_2460_, 0, v_stx_2440_);
lean_ctor_set(v___x_2460_, 1, v___x_2459_);
v___x_2461_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(v_stx_2440_, v___x_2460_, v___y_2442_, v___y_2443_);
lean_dec(v_stx_2440_);
return v___x_2461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___boxed(lean_object* v_linterOption_2465_, lean_object* v_stx_2466_, lean_object* v_msg_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v_res_2471_; 
v_res_2471_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v_linterOption_2465_, v_stx_2466_, v_msg_2467_, v___y_2468_, v___y_2469_);
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
return v_res_2471_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1(void){
_start:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2473_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__0));
v___x_2474_ = l_Lean_stringToMessageData(v___x_2473_);
return v___x_2474_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3(void){
_start:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2476_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__2));
v___x_2477_ = l_Lean_stringToMessageData(v___x_2476_);
return v___x_2477_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5(void){
_start:
{
lean_object* v___x_2479_; lean_object* v___x_2480_; 
v___x_2479_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__4));
v___x_2480_ = l_Lean_stringToMessageData(v___x_2479_);
return v___x_2480_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__7(void){
_start:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__6));
v___x_2483_ = l_Lean_stringToMessageData(v___x_2482_);
return v___x_2483_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9(void){
_start:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2485_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__8));
v___x_2486_ = l_Lean_stringToMessageData(v___x_2485_);
return v___x_2486_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__11(void){
_start:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__10));
v___x_2489_ = l_Lean_stringToMessageData(v___x_2488_);
return v___x_2489_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__13(void){
_start:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2491_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__12));
v___x_2492_ = l_Lean_stringToMessageData(v___x_2491_);
return v___x_2492_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__15(void){
_start:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2494_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__14));
v___x_2495_ = l_Lean_stringToMessageData(v___x_2494_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax(lean_object* v_stx_2496_, lean_object* v_macroStack_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_){
_start:
{
lean_object* v___x_2501_; lean_object* v_env_2502_; lean_object* v___x_2503_; lean_object* v_toEnvExtension_2504_; lean_object* v_asyncMode_2505_; lean_object* v___x_2506_; uint8_t v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v_state_2510_; lean_object* v___x_2512_; uint8_t v_isShared_2513_; uint8_t v_isSharedCheck_2687_; 
v___x_2501_ = lean_st_ref_get(v_a_2499_);
v_env_2502_ = lean_ctor_get(v___x_2501_, 0);
lean_inc_ref(v_env_2502_);
lean_dec(v___x_2501_);
v___x_2503_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_2504_ = lean_ctor_get(v___x_2503_, 0);
v_asyncMode_2505_ = lean_ctor_get(v_toEnvExtension_2504_, 2);
v___x_2506_ = lean_box(0);
v___x_2507_ = 0;
v___x_2508_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_2509_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2508_, v_toEnvExtension_2504_, v_env_2502_, v_asyncMode_2505_, v___x_2506_, v___x_2507_);
lean_dec_ref(v_env_2502_);
v_state_2510_ = lean_ctor_get(v___x_2509_, 1);
v_isSharedCheck_2687_ = !lean_is_exclusive(v___x_2509_);
if (v_isSharedCheck_2687_ == 0)
{
lean_object* v_unused_2688_; 
v_unused_2688_ = lean_ctor_get(v___x_2509_, 0);
lean_dec(v_unused_2688_);
v___x_2512_ = v___x_2509_;
v_isShared_2513_ = v_isSharedCheck_2687_;
goto v_resetjp_2511_;
}
else
{
lean_inc(v_state_2510_);
lean_dec(v___x_2509_);
v___x_2512_ = lean_box(0);
v_isShared_2513_ = v_isSharedCheck_2687_;
goto v_resetjp_2511_;
}
v_resetjp_2511_:
{
lean_object* v_snd_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2685_; 
v_snd_2514_ = lean_ctor_get(v_state_2510_, 1);
v_isSharedCheck_2685_ = !lean_is_exclusive(v_state_2510_);
if (v_isSharedCheck_2685_ == 0)
{
lean_object* v_unused_2686_; 
v_unused_2686_ = lean_ctor_get(v_state_2510_, 0);
lean_dec(v_unused_2686_);
v___x_2516_ = v_state_2510_;
v_isShared_2517_ = v_isSharedCheck_2685_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_snd_2514_);
lean_dec(v_state_2510_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2685_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
lean_inc(v_stx_2496_);
v___x_2518_ = l_Lean_Syntax_getKind(v_stx_2496_);
v___x_2519_ = lean_thunk_get_own(v_snd_2514_);
lean_dec(v_snd_2514_);
v___x_2520_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2519_, v___x_2518_);
lean_dec(v___x_2519_);
if (lean_obj_tag(v___x_2520_) == 1)
{
lean_object* v_val_2521_; lean_object* v___x_2522_; lean_object* v_a_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2682_; 
v_val_2521_ = lean_ctor_get(v___x_2520_, 0);
lean_inc(v_val_2521_);
lean_dec_ref_known(v___x_2520_, 1);
v___x_2522_ = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v_a_2498_, v_a_2499_);
v_a_2523_ = lean_ctor_get(v___x_2522_, 0);
v_isSharedCheck_2682_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2682_ == 0)
{
v___x_2525_ = v___x_2522_;
v_isShared_2526_ = v_isSharedCheck_2682_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_a_2523_);
lean_dec(v___x_2522_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2682_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
lean_object* v___x_2527_; uint8_t v___x_2528_; 
v___x_2527_ = l_Lean_Linter_linter_deprecated_syntax;
v___x_2528_ = l_Lean_Linter_getLinterValue(v___x_2527_, v_a_2523_);
lean_dec(v_a_2523_);
if (v___x_2528_ == 0)
{
lean_object* v___x_2529_; lean_object* v___x_2531_; 
lean_dec(v_val_2521_);
lean_dec(v___x_2518_);
lean_del_object(v___x_2516_);
lean_del_object(v___x_2512_);
lean_dec(v_macroStack_2497_);
lean_dec(v_stx_2496_);
v___x_2529_ = lean_box(0);
if (v_isShared_2526_ == 0)
{
lean_ctor_set(v___x_2525_, 0, v___x_2529_);
v___x_2531_ = v___x_2525_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2529_);
v___x_2531_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
return v___x_2531_;
}
}
else
{
lean_object* v___x_2533_; 
lean_del_object(v___x_2525_);
v___x_2533_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_stx_2496_, v_a_2498_);
if (lean_obj_tag(v___x_2533_) == 0)
{
lean_object* v_a_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2673_; 
v_a_2534_ = lean_ctor_get(v___x_2533_, 0);
v_isSharedCheck_2673_ = !lean_is_exclusive(v___x_2533_);
if (v_isSharedCheck_2673_ == 0)
{
v___x_2536_ = v___x_2533_;
v_isShared_2537_ = v_isSharedCheck_2673_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_a_2534_);
lean_dec(v___x_2533_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2673_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
uint8_t v___x_2538_; 
v___x_2538_ = lean_unbox(v_a_2534_);
lean_dec(v_a_2534_);
if (v___x_2538_ == 0)
{
lean_object* v___x_2539_; lean_object* v___x_2541_; 
lean_dec(v_val_2521_);
lean_dec(v___x_2518_);
lean_del_object(v___x_2516_);
lean_del_object(v___x_2512_);
lean_dec(v_macroStack_2497_);
lean_dec(v_stx_2496_);
v___x_2539_ = lean_box(0);
if (v_isShared_2537_ == 0)
{
lean_ctor_set(v___x_2536_, 0, v___x_2539_);
v___x_2541_ = v___x_2536_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v___x_2539_);
v___x_2541_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
return v___x_2541_;
}
}
else
{
lean_object* v___x_2543_; lean_object* v___x_2544_; 
lean_del_object(v___x_2536_);
v___x_2543_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(v_val_2521_);
v___x_2544_ = l_Lean_Syntax_getHeadInfo(v_stx_2496_);
if (lean_obj_tag(v___x_2544_) == 0)
{
lean_object* v___x_2545_; 
lean_dec_ref_known(v___x_2544_, 4);
lean_dec(v_macroStack_2497_);
lean_inc(v_stx_2496_);
v___x_2545_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2496_, v_a_2498_, v_a_2499_);
if (lean_obj_tag(v___x_2545_) == 0)
{
lean_object* v_a_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2550_; 
v_a_2546_ = lean_ctor_get(v___x_2545_, 0);
lean_inc(v_a_2546_);
lean_dec_ref_known(v___x_2545_, 1);
v___x_2547_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1);
v___x_2548_ = l_Lean_MessageData_ofName(v___x_2518_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set_tag(v___x_2516_, 7);
lean_ctor_set(v___x_2516_, 1, v___x_2548_);
lean_ctor_set(v___x_2516_, 0, v___x_2547_);
v___x_2550_ = v___x_2516_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2567_, 1, v___x_2548_);
v___x_2550_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
lean_object* v___x_2551_; lean_object* v___x_2553_; 
v___x_2551_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__3, &l_Lean_Elab_checkDeprecatedSyntax___closed__3_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3);
if (v_isShared_2513_ == 0)
{
lean_ctor_set_tag(v___x_2512_, 7);
lean_ctor_set(v___x_2512_, 1, v___x_2551_);
lean_ctor_set(v___x_2512_, 0, v___x_2550_);
v___x_2553_ = v___x_2512_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v___x_2550_);
lean_ctor_set(v_reuseFailAlloc_2566_, 1, v___x_2551_);
v___x_2553_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2554_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2554_, 0, v___x_2553_);
lean_ctor_set(v___x_2554_, 1, v___x_2543_);
v___x_2555_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2554_);
lean_ctor_set(v___x_2555_, 1, v_a_2546_);
v___x_2556_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2527_, v_stx_2496_, v___x_2555_, v_a_2498_, v_a_2499_);
if (lean_obj_tag(v___x_2556_) == 0)
{
lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2564_; 
v_isSharedCheck_2564_ = !lean_is_exclusive(v___x_2556_);
if (v_isSharedCheck_2564_ == 0)
{
lean_object* v_unused_2565_; 
v_unused_2565_ = lean_ctor_get(v___x_2556_, 0);
lean_dec(v_unused_2565_);
v___x_2558_ = v___x_2556_;
v_isShared_2559_ = v_isSharedCheck_2564_;
goto v_resetjp_2557_;
}
else
{
lean_dec(v___x_2556_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2564_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
lean_object* v___x_2560_; lean_object* v___x_2562_; 
v___x_2560_ = lean_box(0);
if (v_isShared_2559_ == 0)
{
lean_ctor_set(v___x_2558_, 0, v___x_2560_);
v___x_2562_ = v___x_2558_;
goto v_reusejp_2561_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v___x_2560_);
v___x_2562_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2561_;
}
v_reusejp_2561_:
{
return v___x_2562_;
}
}
}
else
{
return v___x_2556_;
}
}
}
}
else
{
lean_object* v_a_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2575_; 
lean_dec_ref(v___x_2543_);
lean_dec(v___x_2518_);
lean_del_object(v___x_2516_);
lean_del_object(v___x_2512_);
lean_dec(v_stx_2496_);
v_a_2568_ = lean_ctor_get(v___x_2545_, 0);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2570_ = v___x_2545_;
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_a_2568_);
lean_dec(v___x_2545_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v___x_2573_; 
if (v_isShared_2571_ == 0)
{
v___x_2573_ = v___x_2570_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_a_2568_);
v___x_2573_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
return v___x_2573_;
}
}
}
}
else
{
lean_dec(v___x_2544_);
if (lean_obj_tag(v_macroStack_2497_) == 0)
{
lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2579_; 
v___x_2576_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1);
v___x_2577_ = l_Lean_MessageData_ofName(v___x_2518_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set_tag(v___x_2516_, 7);
lean_ctor_set(v___x_2516_, 1, v___x_2577_);
lean_ctor_set(v___x_2516_, 0, v___x_2576_);
v___x_2579_ = v___x_2516_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2586_; 
v_reuseFailAlloc_2586_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2586_, 0, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2586_, 1, v___x_2577_);
v___x_2579_ = v_reuseFailAlloc_2586_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
lean_object* v___x_2580_; lean_object* v___x_2582_; 
v___x_2580_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__3, &l_Lean_Elab_checkDeprecatedSyntax___closed__3_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3);
if (v_isShared_2513_ == 0)
{
lean_ctor_set_tag(v___x_2512_, 7);
lean_ctor_set(v___x_2512_, 1, v___x_2580_);
lean_ctor_set(v___x_2512_, 0, v___x_2579_);
v___x_2582_ = v___x_2512_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v___x_2579_);
lean_ctor_set(v_reuseFailAlloc_2585_, 1, v___x_2580_);
v___x_2582_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2583_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
lean_ctor_set(v___x_2583_, 1, v___x_2543_);
v___x_2584_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2527_, v_stx_2496_, v___x_2583_, v_a_2498_, v_a_2499_);
return v___x_2584_;
}
}
}
else
{
lean_object* v_head_2587_; lean_object* v_tail_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2672_; 
lean_dec(v_stx_2496_);
v_head_2587_ = lean_ctor_get(v_macroStack_2497_, 0);
v_tail_2588_ = lean_ctor_get(v_macroStack_2497_, 1);
v_isSharedCheck_2672_ = !lean_is_exclusive(v_macroStack_2497_);
if (v_isSharedCheck_2672_ == 0)
{
v___x_2590_ = v_macroStack_2497_;
v_isShared_2591_ = v_isSharedCheck_2672_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_tail_2588_);
lean_inc(v_head_2587_);
lean_dec(v_macroStack_2497_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2672_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
if (lean_obj_tag(v_tail_2588_) == 0)
{
lean_object* v_before_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2616_; 
v_before_2592_ = lean_ctor_get(v_head_2587_, 0);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_head_2587_);
if (v_isSharedCheck_2616_ == 0)
{
lean_object* v_unused_2617_; 
v_unused_2617_ = lean_ctor_get(v_head_2587_, 1);
lean_dec(v_unused_2617_);
v___x_2594_ = v_head_2587_;
v_isShared_2595_ = v_isSharedCheck_2616_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_before_2592_);
lean_dec(v_head_2587_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2616_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2600_; 
v___x_2596_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__5, &l_Lean_Elab_checkDeprecatedSyntax___closed__5_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5);
lean_inc(v_before_2592_);
v___x_2597_ = l_Lean_Syntax_getKind(v_before_2592_);
v___x_2598_ = l_Lean_MessageData_ofName(v___x_2597_);
if (v_isShared_2595_ == 0)
{
lean_ctor_set_tag(v___x_2594_, 7);
lean_ctor_set(v___x_2594_, 1, v___x_2598_);
lean_ctor_set(v___x_2594_, 0, v___x_2596_);
v___x_2600_ = v___x_2594_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v___x_2596_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v___x_2598_);
v___x_2600_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
lean_object* v___x_2601_; lean_object* v___x_2603_; 
v___x_2601_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__7, &l_Lean_Elab_checkDeprecatedSyntax___closed__7_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__7);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 7);
lean_ctor_set(v___x_2590_, 1, v___x_2601_);
lean_ctor_set(v___x_2590_, 0, v___x_2600_);
v___x_2603_ = v___x_2590_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2614_; 
v_reuseFailAlloc_2614_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2614_, 0, v___x_2600_);
lean_ctor_set(v_reuseFailAlloc_2614_, 1, v___x_2601_);
v___x_2603_ = v_reuseFailAlloc_2614_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
lean_object* v___x_2604_; lean_object* v___x_2606_; 
v___x_2604_ = l_Lean_MessageData_ofName(v___x_2518_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set_tag(v___x_2516_, 7);
lean_ctor_set(v___x_2516_, 1, v___x_2604_);
lean_ctor_set(v___x_2516_, 0, v___x_2603_);
v___x_2606_ = v___x_2516_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v___x_2603_);
lean_ctor_set(v_reuseFailAlloc_2613_, 1, v___x_2604_);
v___x_2606_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
lean_object* v___x_2607_; lean_object* v___x_2609_; 
v___x_2607_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2513_ == 0)
{
lean_ctor_set_tag(v___x_2512_, 7);
lean_ctor_set(v___x_2512_, 1, v___x_2607_);
lean_ctor_set(v___x_2512_, 0, v___x_2606_);
v___x_2609_ = v___x_2512_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2612_; 
v_reuseFailAlloc_2612_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2612_, 0, v___x_2606_);
lean_ctor_set(v_reuseFailAlloc_2612_, 1, v___x_2607_);
v___x_2609_ = v_reuseFailAlloc_2612_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
v___x_2610_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2609_);
lean_ctor_set(v___x_2610_, 1, v___x_2543_);
v___x_2611_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2527_, v_before_2592_, v___x_2610_, v_a_2498_, v_a_2499_);
return v___x_2611_;
}
}
}
}
}
}
else
{
lean_object* v_head_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2670_; 
v_head_2618_ = lean_ctor_get(v_tail_2588_, 0);
v_isSharedCheck_2670_ = !lean_is_exclusive(v_tail_2588_);
if (v_isSharedCheck_2670_ == 0)
{
lean_object* v_unused_2671_; 
v_unused_2671_ = lean_ctor_get(v_tail_2588_, 1);
lean_dec(v_unused_2671_);
v___x_2620_ = v_tail_2588_;
v_isShared_2621_ = v_isSharedCheck_2670_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_head_2618_);
lean_dec(v_tail_2588_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2670_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v_before_2622_; lean_object* v___x_2624_; uint8_t v_isShared_2625_; uint8_t v_isSharedCheck_2668_; 
v_before_2622_ = lean_ctor_get(v_head_2587_, 0);
v_isSharedCheck_2668_ = !lean_is_exclusive(v_head_2587_);
if (v_isSharedCheck_2668_ == 0)
{
lean_object* v_unused_2669_; 
v_unused_2669_ = lean_ctor_get(v_head_2587_, 1);
lean_dec(v_unused_2669_);
v___x_2624_ = v_head_2587_;
v_isShared_2625_ = v_isSharedCheck_2668_;
goto v_resetjp_2623_;
}
else
{
lean_inc(v_before_2622_);
lean_dec(v_head_2587_);
v___x_2624_ = lean_box(0);
v_isShared_2625_ = v_isSharedCheck_2668_;
goto v_resetjp_2623_;
}
v_resetjp_2623_:
{
lean_object* v_before_2626_; lean_object* v___x_2628_; uint8_t v_isShared_2629_; uint8_t v_isSharedCheck_2666_; 
v_before_2626_ = lean_ctor_get(v_head_2618_, 0);
v_isSharedCheck_2666_ = !lean_is_exclusive(v_head_2618_);
if (v_isSharedCheck_2666_ == 0)
{
lean_object* v_unused_2667_; 
v_unused_2667_ = lean_ctor_get(v_head_2618_, 1);
lean_dec(v_unused_2667_);
v___x_2628_ = v_head_2618_;
v_isShared_2629_ = v_isSharedCheck_2666_;
goto v_resetjp_2627_;
}
else
{
lean_inc(v_before_2626_);
lean_dec(v_head_2618_);
v___x_2628_ = lean_box(0);
v_isShared_2629_ = v_isSharedCheck_2666_;
goto v_resetjp_2627_;
}
v_resetjp_2627_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___y_2633_; uint8_t v___x_2659_; 
v___x_2630_ = l_Lean_Syntax_getKind(v_before_2626_);
lean_inc(v_before_2622_);
v___x_2631_ = l_Lean_Syntax_getKind(v_before_2622_);
v___x_2659_ = lean_name_eq(v___x_2630_, v___x_2631_);
if (v___x_2659_ == 0)
{
lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
v___x_2660_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__13, &l_Lean_Elab_checkDeprecatedSyntax___closed__13_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__13);
v___x_2661_ = l_Lean_MessageData_ofName(v___x_2630_);
v___x_2662_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2660_);
lean_ctor_set(v___x_2662_, 1, v___x_2661_);
v___x_2663_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__15, &l_Lean_Elab_checkDeprecatedSyntax___closed__15_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__15);
v___x_2664_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2662_);
lean_ctor_set(v___x_2664_, 1, v___x_2663_);
v___y_2633_ = v___x_2664_;
goto v___jp_2632_;
}
else
{
lean_object* v___x_2665_; 
lean_dec(v___x_2630_);
v___x_2665_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
v___y_2633_ = v___x_2665_;
goto v___jp_2632_;
}
v___jp_2632_:
{
lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2637_; 
v___x_2634_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__5, &l_Lean_Elab_checkDeprecatedSyntax___closed__5_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5);
v___x_2635_ = l_Lean_MessageData_ofName(v___x_2631_);
if (v_isShared_2629_ == 0)
{
lean_ctor_set_tag(v___x_2628_, 7);
lean_ctor_set(v___x_2628_, 1, v___x_2635_);
lean_ctor_set(v___x_2628_, 0, v___x_2634_);
v___x_2637_ = v___x_2628_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v___x_2634_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v___x_2635_);
v___x_2637_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
lean_object* v___x_2638_; lean_object* v___x_2640_; 
v___x_2638_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2621_ == 0)
{
lean_ctor_set_tag(v___x_2620_, 7);
lean_ctor_set(v___x_2620_, 1, v___x_2638_);
lean_ctor_set(v___x_2620_, 0, v___x_2637_);
v___x_2640_ = v___x_2620_;
goto v_reusejp_2639_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2637_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v___x_2638_);
v___x_2640_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2639_;
}
v_reusejp_2639_:
{
lean_object* v___x_2642_; 
if (v_isShared_2625_ == 0)
{
lean_ctor_set_tag(v___x_2624_, 7);
lean_ctor_set(v___x_2624_, 1, v___y_2633_);
lean_ctor_set(v___x_2624_, 0, v___x_2640_);
v___x_2642_ = v___x_2624_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v___y_2633_);
v___x_2642_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
lean_object* v___x_2643_; lean_object* v___x_2645_; 
v___x_2643_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__11, &l_Lean_Elab_checkDeprecatedSyntax___closed__11_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__11);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 7);
lean_ctor_set(v___x_2590_, 1, v___x_2643_);
lean_ctor_set(v___x_2590_, 0, v___x_2642_);
v___x_2645_ = v___x_2590_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2642_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v___x_2643_);
v___x_2645_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
lean_object* v___x_2646_; lean_object* v___x_2648_; 
v___x_2646_ = l_Lean_MessageData_ofName(v___x_2518_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set_tag(v___x_2516_, 7);
lean_ctor_set(v___x_2516_, 1, v___x_2646_);
lean_ctor_set(v___x_2516_, 0, v___x_2645_);
v___x_2648_ = v___x_2516_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2645_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v___x_2646_);
v___x_2648_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
lean_object* v___x_2650_; 
if (v_isShared_2513_ == 0)
{
lean_ctor_set_tag(v___x_2512_, 7);
lean_ctor_set(v___x_2512_, 1, v___x_2638_);
lean_ctor_set(v___x_2512_, 0, v___x_2648_);
v___x_2650_ = v___x_2512_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v___x_2648_);
lean_ctor_set(v_reuseFailAlloc_2653_, 1, v___x_2638_);
v___x_2650_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2649_;
}
v_reusejp_2649_:
{
lean_object* v___x_2651_; lean_object* v___x_2652_; 
v___x_2651_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2651_, 0, v___x_2650_);
lean_ctor_set(v___x_2651_, 1, v___x_2543_);
v___x_2652_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2527_, v_before_2622_, v___x_2651_, v_a_2498_, v_a_2499_);
return v___x_2652_;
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
}
}
}
}
}
else
{
lean_object* v_a_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2681_; 
lean_dec(v_val_2521_);
lean_dec(v___x_2518_);
lean_del_object(v___x_2516_);
lean_del_object(v___x_2512_);
lean_dec(v_macroStack_2497_);
lean_dec(v_stx_2496_);
v_a_2674_ = lean_ctor_get(v___x_2533_, 0);
v_isSharedCheck_2681_ = !lean_is_exclusive(v___x_2533_);
if (v_isSharedCheck_2681_ == 0)
{
v___x_2676_ = v___x_2533_;
v_isShared_2677_ = v_isSharedCheck_2681_;
goto v_resetjp_2675_;
}
else
{
lean_inc(v_a_2674_);
lean_dec(v___x_2533_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2681_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v___x_2679_; 
if (v_isShared_2677_ == 0)
{
v___x_2679_ = v___x_2676_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v_a_2674_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
}
}
}
}
}
}
else
{
lean_object* v___x_2683_; lean_object* v___x_2684_; 
lean_dec(v___x_2520_);
lean_dec(v___x_2518_);
lean_del_object(v___x_2516_);
lean_del_object(v___x_2512_);
lean_dec(v_macroStack_2497_);
lean_dec(v_stx_2496_);
v___x_2683_ = lean_box(0);
v___x_2684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2684_, 0, v___x_2683_);
return v___x_2684_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax___boxed(lean_object* v_stx_2689_, lean_object* v_macroStack_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_){
_start:
{
lean_object* v_res_2694_; 
v_res_2694_ = l_Lean_Elab_checkDeprecatedSyntax(v_stx_2689_, v_macroStack_2690_, v_a_2691_, v_a_2692_);
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
return v_res_2694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(lean_object* v_o_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v_o_2695_, v___y_2697_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___boxed(lean_object* v_o_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v_res_2704_; 
v_res_2704_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(v_o_2700_, v___y_2701_, v___y_2702_);
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
return v_res_2704_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1(void){
_start:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2706_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0));
v___x_2707_ = l_Lean_stringToMessageData(v___x_2706_);
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax(lean_object* v_stx_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_){
_start:
{
lean_object* v___x_2712_; lean_object* v_env_2713_; lean_object* v___x_2714_; lean_object* v_toEnvExtension_2715_; lean_object* v_asyncMode_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v_state_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2800_; 
v___x_2712_ = lean_st_ref_get(v_a_2710_);
v_env_2713_ = lean_ctor_get(v___x_2712_, 0);
lean_inc_ref(v_env_2713_);
lean_dec(v___x_2712_);
v___x_2714_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_2715_ = lean_ctor_get(v___x_2714_, 0);
v_asyncMode_2716_ = lean_ctor_get(v_toEnvExtension_2715_, 2);
v___x_2717_ = lean_box(0);
v___x_2718_ = 0;
v___x_2719_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_2720_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2719_, v_toEnvExtension_2715_, v_env_2713_, v_asyncMode_2716_, v___x_2717_, v___x_2718_);
lean_dec_ref(v_env_2713_);
v_state_2721_ = lean_ctor_get(v___x_2720_, 1);
v_isSharedCheck_2800_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2800_ == 0)
{
lean_object* v_unused_2801_; 
v_unused_2801_ = lean_ctor_get(v___x_2720_, 0);
lean_dec(v_unused_2801_);
v___x_2723_ = v___x_2720_;
v_isShared_2724_ = v_isSharedCheck_2800_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_state_2721_);
lean_dec(v___x_2720_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2800_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v_snd_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2798_; 
v_snd_2725_ = lean_ctor_get(v_state_2721_, 1);
v_isSharedCheck_2798_ = !lean_is_exclusive(v_state_2721_);
if (v_isSharedCheck_2798_ == 0)
{
lean_object* v_unused_2799_; 
v_unused_2799_ = lean_ctor_get(v_state_2721_, 0);
lean_dec(v_unused_2799_);
v___x_2727_ = v_state_2721_;
v_isShared_2728_ = v_isSharedCheck_2798_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_snd_2725_);
lean_dec(v_state_2721_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2798_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2729_ = lean_thunk_get_own(v_snd_2725_);
lean_dec(v_snd_2725_);
lean_inc(v_stx_2708_);
v___x_2730_ = l_Lean_Syntax_getKind(v_stx_2708_);
v___x_2731_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2729_, v___x_2730_);
lean_dec(v___x_2729_);
if (lean_obj_tag(v___x_2731_) == 1)
{
lean_object* v_val_2732_; lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2795_; 
v_val_2732_ = lean_ctor_get(v___x_2731_, 0);
v_isSharedCheck_2795_ = !lean_is_exclusive(v___x_2731_);
if (v_isSharedCheck_2795_ == 0)
{
v___x_2734_ = v___x_2731_;
v_isShared_2735_ = v_isSharedCheck_2795_;
goto v_resetjp_2733_;
}
else
{
lean_inc(v_val_2732_);
lean_dec(v___x_2731_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2795_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v___x_2736_; 
v___x_2736_ = l_Lean_Syntax_getHeadInfo(v_stx_2708_);
if (lean_obj_tag(v___x_2736_) == 1)
{
lean_object* v___x_2737_; lean_object* v___x_2739_; 
lean_dec_ref_known(v___x_2736_, 2);
lean_dec(v_val_2732_);
lean_dec(v___x_2730_);
lean_del_object(v___x_2727_);
lean_del_object(v___x_2723_);
lean_dec(v_stx_2708_);
v___x_2737_ = lean_box(0);
if (v_isShared_2735_ == 0)
{
lean_ctor_set_tag(v___x_2734_, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2737_);
v___x_2739_ = v___x_2734_;
goto v_reusejp_2738_;
}
else
{
lean_object* v_reuseFailAlloc_2740_; 
v_reuseFailAlloc_2740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2740_, 0, v___x_2737_);
v___x_2739_ = v_reuseFailAlloc_2740_;
goto v_reusejp_2738_;
}
v_reusejp_2738_:
{
return v___x_2739_;
}
}
else
{
lean_object* v___x_2741_; lean_object* v_a_2742_; lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2794_; 
lean_dec(v___x_2736_);
lean_del_object(v___x_2734_);
v___x_2741_ = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v_a_2709_, v_a_2710_);
v_a_2742_ = lean_ctor_get(v___x_2741_, 0);
v_isSharedCheck_2794_ = !lean_is_exclusive(v___x_2741_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2744_ = v___x_2741_;
v_isShared_2745_ = v_isSharedCheck_2794_;
goto v_resetjp_2743_;
}
else
{
lean_inc(v_a_2742_);
lean_dec(v___x_2741_);
v___x_2744_ = lean_box(0);
v_isShared_2745_ = v_isSharedCheck_2794_;
goto v_resetjp_2743_;
}
v_resetjp_2743_:
{
lean_object* v___x_2746_; uint8_t v___x_2747_; 
v___x_2746_ = l_Lean_Linter_linter_deprecated_syntax;
v___x_2747_ = l_Lean_Linter_getLinterValue(v___x_2746_, v_a_2742_);
lean_dec(v_a_2742_);
if (v___x_2747_ == 0)
{
lean_object* v___x_2748_; lean_object* v___x_2750_; 
lean_dec(v_val_2732_);
lean_dec(v___x_2730_);
lean_del_object(v___x_2727_);
lean_del_object(v___x_2723_);
lean_dec(v_stx_2708_);
v___x_2748_ = lean_box(0);
if (v_isShared_2745_ == 0)
{
lean_ctor_set(v___x_2744_, 0, v___x_2748_);
v___x_2750_ = v___x_2744_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v___x_2748_);
v___x_2750_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
return v___x_2750_;
}
}
else
{
lean_object* v___x_2752_; 
lean_del_object(v___x_2744_);
v___x_2752_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_stx_2708_, v_a_2709_);
if (lean_obj_tag(v___x_2752_) == 0)
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2785_; 
v_a_2753_ = lean_ctor_get(v___x_2752_, 0);
v_isSharedCheck_2785_ = !lean_is_exclusive(v___x_2752_);
if (v_isSharedCheck_2785_ == 0)
{
v___x_2755_ = v___x_2752_;
v_isShared_2756_ = v_isSharedCheck_2785_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v___x_2752_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2785_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
uint8_t v___x_2757_; 
v___x_2757_ = lean_unbox(v_a_2753_);
lean_dec(v_a_2753_);
if (v___x_2757_ == 0)
{
lean_object* v___x_2758_; lean_object* v___x_2760_; 
lean_dec(v_val_2732_);
lean_dec(v___x_2730_);
lean_del_object(v___x_2727_);
lean_del_object(v___x_2723_);
lean_dec(v_stx_2708_);
v___x_2758_ = lean_box(0);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 0, v___x_2758_);
v___x_2760_ = v___x_2755_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v___x_2758_);
v___x_2760_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
return v___x_2760_;
}
}
else
{
lean_object* v___x_2762_; 
lean_del_object(v___x_2755_);
lean_inc(v_stx_2708_);
v___x_2762_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2708_, v_a_2709_, v_a_2710_);
if (lean_obj_tag(v___x_2762_) == 0)
{
lean_object* v_a_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2767_; 
v_a_2763_ = lean_ctor_get(v___x_2762_, 0);
lean_inc(v_a_2763_);
lean_dec_ref_known(v___x_2762_, 1);
v___x_2764_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1);
v___x_2765_ = l_Lean_MessageData_ofName(v___x_2730_);
if (v_isShared_2728_ == 0)
{
lean_ctor_set_tag(v___x_2727_, 7);
lean_ctor_set(v___x_2727_, 1, v___x_2765_);
lean_ctor_set(v___x_2727_, 0, v___x_2764_);
v___x_2767_ = v___x_2727_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2776_; 
v_reuseFailAlloc_2776_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2776_, 0, v___x_2764_);
lean_ctor_set(v_reuseFailAlloc_2776_, 1, v___x_2765_);
v___x_2767_ = v_reuseFailAlloc_2776_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
lean_object* v___x_2768_; lean_object* v___x_2770_; 
v___x_2768_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2724_ == 0)
{
lean_ctor_set_tag(v___x_2723_, 7);
lean_ctor_set(v___x_2723_, 1, v___x_2768_);
lean_ctor_set(v___x_2723_, 0, v___x_2767_);
v___x_2770_ = v___x_2723_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v___x_2767_);
lean_ctor_set(v_reuseFailAlloc_2775_, 1, v___x_2768_);
v___x_2770_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2771_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(v_val_2732_);
v___x_2772_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2770_);
lean_ctor_set(v___x_2772_, 1, v___x_2771_);
v___x_2773_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2772_);
lean_ctor_set(v___x_2773_, 1, v_a_2763_);
v___x_2774_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2746_, v_stx_2708_, v___x_2773_, v_a_2709_, v_a_2710_);
return v___x_2774_;
}
}
}
else
{
lean_object* v_a_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2784_; 
lean_dec(v_val_2732_);
lean_dec(v___x_2730_);
lean_del_object(v___x_2727_);
lean_del_object(v___x_2723_);
lean_dec(v_stx_2708_);
v_a_2777_ = lean_ctor_get(v___x_2762_, 0);
v_isSharedCheck_2784_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2784_ == 0)
{
v___x_2779_ = v___x_2762_;
v_isShared_2780_ = v_isSharedCheck_2784_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_a_2777_);
lean_dec(v___x_2762_);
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
lean_object* v_a_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2793_; 
lean_dec(v_val_2732_);
lean_dec(v___x_2730_);
lean_del_object(v___x_2727_);
lean_del_object(v___x_2723_);
lean_dec(v_stx_2708_);
v_a_2786_ = lean_ctor_get(v___x_2752_, 0);
v_isSharedCheck_2793_ = !lean_is_exclusive(v___x_2752_);
if (v_isSharedCheck_2793_ == 0)
{
v___x_2788_ = v___x_2752_;
v_isShared_2789_ = v_isSharedCheck_2793_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_a_2786_);
lean_dec(v___x_2752_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2793_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2791_; 
if (v_isShared_2789_ == 0)
{
v___x_2791_ = v___x_2788_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v_a_2786_);
v___x_2791_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
return v___x_2791_;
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
lean_object* v___x_2796_; lean_object* v___x_2797_; 
lean_dec(v___x_2731_);
lean_dec(v___x_2730_);
lean_del_object(v___x_2727_);
lean_del_object(v___x_2723_);
lean_dec(v_stx_2708_);
v___x_2796_ = lean_box(0);
v___x_2797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2796_);
return v___x_2797_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___boxed(lean_object* v_stx_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Lean_Elab_checkDeprecatedQuotedSyntax(v_stx_2802_, v_a_2803_, v_a_2804_);
lean_dec(v_a_2804_);
lean_dec_ref(v_a_2803_);
return v_res_2806_;
}
}
lean_object* runtime_initialize_Lean_MonadEnv(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_DeprecatedSyntax_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated_syntax = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated_syntax);
lean_dec_ref(res);
res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_deprecatedSyntaxExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_deprecatedSyntaxExt);
lean_dec_ref(res);
res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_deprecatedSyntaxReplacementExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_deprecatedSyntaxReplacementExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_DeprecatedSyntax_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_MonadEnv(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* initialize_Lean_Elab_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_DeprecatedSyntax_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_DeprecatedSyntax_FormatReplacement(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeprecatedSyntax_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_DeprecatedSyntax_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_DeprecatedSyntax_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
