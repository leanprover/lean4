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
size_t lean_array_size(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_shouldCheckDeprecated___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Environment_evalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object*);
struct lean_results_1 l_Lean_Elab_DeprecatedSyntax_formatReplacement(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_();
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Macro"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 205, 218, 0, 241, 122, 66, 251)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0_value;
static const lean_ctor_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Replace the deprecated syntax:"};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0 = (const lean_object*)&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkDeprecatedSyntax(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "quotation uses deprecated syntax `"};
static const lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0 = (const lean_object*)&l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkDeprecatedQuotedSyntax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_43_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_));
v___x_44_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_));
v___x_45_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4__spec__0(v___x_43_, v___x_44_, v___x_45_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4____boxed(lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4_();
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(lean_object* v_m_50_, lean_object* v_e_51_){
_start:
{
lean_object* v_kind_52_; lean_object* v___x_53_; 
v_kind_52_ = lean_ctor_get(v_e_51_, 0);
lean_inc(v_kind_52_);
v___x_53_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_kind_52_, v_e_51_, v_m_50_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(lean_object* v_es_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_array_mk(v_es_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_56_, size_t v_i_57_, size_t v_stop_58_, lean_object* v_b_59_){
_start:
{
uint8_t v___x_60_; 
v___x_60_ = lean_usize_dec_eq(v_i_57_, v_stop_58_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; lean_object* v_kind_62_; lean_object* v___x_63_; size_t v___x_64_; size_t v___x_65_; 
v___x_61_ = lean_array_uget_borrowed(v_as_56_, v_i_57_);
v_kind_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v___x_61_);
lean_inc(v_kind_62_);
v___x_63_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_kind_62_, v___x_61_, v_b_59_);
v___x_64_ = ((size_t)1ULL);
v___x_65_ = lean_usize_add(v_i_57_, v___x_64_);
v_i_57_ = v___x_65_;
v_b_59_ = v___x_63_;
goto _start;
}
else
{
return v_b_59_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_67_, lean_object* v_i_68_, lean_object* v_stop_69_, lean_object* v_b_70_){
_start:
{
size_t v_i_boxed_71_; size_t v_stop_boxed_72_; lean_object* v_res_73_; 
v_i_boxed_71_ = lean_unbox_usize(v_i_68_);
lean_dec(v_i_68_);
v_stop_boxed_72_ = lean_unbox_usize(v_stop_69_);
lean_dec(v_stop_69_);
v_res_73_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(v_as_67_, v_i_boxed_71_, v_stop_boxed_72_, v_b_70_);
lean_dec_ref(v_as_67_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_74_, size_t v_i_75_, size_t v_stop_76_, lean_object* v_b_77_){
_start:
{
lean_object* v___y_79_; uint8_t v___x_83_; 
v___x_83_ = lean_usize_dec_eq(v_i_75_, v_stop_76_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_84_ = lean_array_uget_borrowed(v_as_74_, v_i_75_);
v___x_85_ = lean_unsigned_to_nat(0u);
v___x_86_ = lean_array_get_size(v___x_84_);
v___x_87_ = lean_nat_dec_lt(v___x_85_, v___x_86_);
if (v___x_87_ == 0)
{
v___y_79_ = v_b_77_;
goto v___jp_78_;
}
else
{
size_t v___x_88_; size_t v___x_89_; lean_object* v___x_90_; 
v___x_88_ = ((size_t)0ULL);
v___x_89_ = lean_usize_of_nat(v___x_86_);
v___x_90_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__0(v___x_84_, v___x_88_, v___x_89_, v_b_77_);
v___y_79_ = v___x_90_;
goto v___jp_78_;
}
}
else
{
return v_b_77_;
}
v___jp_78_:
{
size_t v___x_80_; size_t v___x_81_; 
v___x_80_ = ((size_t)1ULL);
v___x_81_ = lean_usize_add(v_i_75_, v___x_80_);
v_i_75_ = v___x_81_;
v_b_77_ = v___y_79_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_91_, lean_object* v_i_92_, lean_object* v_stop_93_, lean_object* v_b_94_){
_start:
{
size_t v_i_boxed_95_; size_t v_stop_boxed_96_; lean_object* v_res_97_; 
v_i_boxed_95_ = lean_unbox_usize(v_i_92_);
lean_dec(v_i_92_);
v_stop_boxed_96_ = lean_unbox_usize(v_stop_93_);
lean_dec(v_stop_93_);
v_res_97_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(v_as_91_, v_i_boxed_95_, v_stop_boxed_96_, v_b_94_);
lean_dec_ref(v_as_91_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0(lean_object* v_initState_98_, lean_object* v_as_99_){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_array_get_size(v_as_99_);
v___x_102_ = lean_nat_dec_lt(v___x_100_, v___x_101_);
if (v___x_102_ == 0)
{
return v_initState_98_;
}
else
{
size_t v___x_103_; size_t v___x_104_; lean_object* v___x_105_; 
v___x_103_ = ((size_t)0ULL);
v___x_104_ = lean_usize_of_nat(v___x_101_);
v___x_105_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0_spec__1(v_as_99_, v___x_103_, v___x_104_, v_initState_98_);
return v___x_105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_106_, lean_object* v_as_107_){
_start:
{
lean_object* v_res_108_; 
v_res_108_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2__spec__0(v_initState_106_, v_as_107_);
lean_dec_ref(v_as_107_);
return v_res_108_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_128_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2____boxed(lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_();
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(lean_object* v_k_133_, lean_object* v_t_134_){
_start:
{
if (!lean_is_scalar(v_t_134_))
{
lean_object* v_k_135_; lean_object* v_v_136_; lean_object* v_l_137_; lean_object* v_r_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_765_; 
v_k_135_ = lean_ctor_get(v_t_134_, 1);
v_v_136_ = lean_ctor_get(v_t_134_, 2);
v_l_137_ = lean_ctor_get(v_t_134_, 3);
v_r_138_ = lean_ctor_get(v_t_134_, 4);
v_isSharedCheck_765_ = !lean_is_exclusive(v_t_134_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; 
v_unused_766_ = lean_ctor_get(v_t_134_, 0);
lean_dec(v_unused_766_);
v___x_140_ = v_t_134_;
v_isShared_141_ = v_isSharedCheck_765_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_r_138_);
lean_inc(v_l_137_);
lean_inc(v_v_136_);
lean_inc(v_k_135_);
lean_dec(v_t_134_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_765_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
uint8_t v___x_142_; 
v___x_142_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_133_, v_k_135_);
switch(v___x_142_)
{
case 0:
{
lean_object* v_impl_143_; lean_object* v___x_144_; 
v_impl_143_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_133_, v_l_137_);
v___x_144_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_143_))
{
if (!lean_is_scalar(v_r_138_))
{
lean_object* v_size_145_; lean_object* v_size_146_; lean_object* v_k_147_; lean_object* v_v_148_; lean_object* v_l_149_; lean_object* v_r_150_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v_size_145_ = lean_ctor_get(v_impl_143_, 0);
v_size_146_ = lean_ctor_get(v_r_138_, 0);
v_k_147_ = lean_ctor_get(v_r_138_, 1);
v_v_148_ = lean_ctor_get(v_r_138_, 2);
v_l_149_ = lean_ctor_get(v_r_138_, 3);
lean_inc(v_l_149_);
v_r_150_ = lean_ctor_get(v_r_138_, 4);
v___x_151_ = lean_unsigned_to_nat(3u);
v___x_152_ = lean_nat_mul(v___x_151_, v_size_145_);
v___x_153_ = lean_nat_dec_lt(v___x_152_, v_size_146_);
lean_dec(v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_157_; 
lean_dec(v_l_149_);
v___x_154_ = lean_nat_add(v___x_144_, v_size_145_);
v___x_155_ = lean_nat_add(v___x_154_, v_size_146_);
lean_dec(v___x_154_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 3, v_impl_143_);
lean_ctor_set(v___x_140_, 0, v___x_155_);
v___x_157_ = v___x_140_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_158_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_158_, 3, v_impl_143_);
lean_ctor_set(v_reuseFailAlloc_158_, 4, v_r_138_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
else
{
lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_213_; 
lean_inc(v_r_150_);
lean_inc(v_v_148_);
lean_inc(v_k_147_);
lean_inc(v_size_146_);
v_isSharedCheck_213_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_213_ == 0)
{
lean_object* v_unused_214_; lean_object* v_unused_215_; lean_object* v_unused_216_; lean_object* v_unused_217_; lean_object* v_unused_218_; 
v_unused_214_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_214_);
v_unused_215_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_r_138_, 2);
lean_dec(v_unused_216_);
v_unused_217_ = lean_ctor_get(v_r_138_, 1);
lean_dec(v_unused_217_);
v_unused_218_ = lean_ctor_get(v_r_138_, 0);
lean_dec(v_unused_218_);
v___x_160_ = v_r_138_;
v_isShared_161_ = v_isSharedCheck_213_;
goto v_resetjp_159_;
}
else
{
lean_dec(v_r_138_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_213_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v_size_162_; lean_object* v_k_163_; lean_object* v_v_164_; lean_object* v_l_165_; lean_object* v_r_166_; lean_object* v_size_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v_size_162_ = lean_ctor_get(v_l_149_, 0);
v_k_163_ = lean_ctor_get(v_l_149_, 1);
v_v_164_ = lean_ctor_get(v_l_149_, 2);
v_l_165_ = lean_ctor_get(v_l_149_, 3);
v_r_166_ = lean_ctor_get(v_l_149_, 4);
v_size_167_ = lean_ctor_get(v_r_150_, 0);
v___x_168_ = lean_unsigned_to_nat(2u);
v___x_169_ = lean_nat_mul(v___x_168_, v_size_167_);
v___x_170_ = lean_nat_dec_lt(v_size_162_, v___x_169_);
lean_dec(v___x_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_198_; 
lean_inc(v_r_166_);
lean_inc(v_l_165_);
lean_inc(v_v_164_);
lean_inc(v_k_163_);
v_isSharedCheck_198_ = !lean_is_exclusive(v_l_149_);
if (v_isSharedCheck_198_ == 0)
{
lean_object* v_unused_199_; lean_object* v_unused_200_; lean_object* v_unused_201_; lean_object* v_unused_202_; lean_object* v_unused_203_; 
v_unused_199_ = lean_ctor_get(v_l_149_, 4);
lean_dec(v_unused_199_);
v_unused_200_ = lean_ctor_get(v_l_149_, 3);
lean_dec(v_unused_200_);
v_unused_201_ = lean_ctor_get(v_l_149_, 2);
lean_dec(v_unused_201_);
v_unused_202_ = lean_ctor_get(v_l_149_, 1);
lean_dec(v_unused_202_);
v_unused_203_ = lean_ctor_get(v_l_149_, 0);
lean_dec(v_unused_203_);
v___x_172_ = v_l_149_;
v_isShared_173_ = v_isSharedCheck_198_;
goto v_resetjp_171_;
}
else
{
lean_dec(v_l_149_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_198_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___y_177_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v___y_188_; 
v___x_174_ = lean_nat_add(v___x_144_, v_size_145_);
v___x_175_ = lean_nat_add(v___x_174_, v_size_146_);
lean_dec(v_size_146_);
if (!lean_is_scalar(v_l_165_))
{
lean_object* v_size_196_; 
v_size_196_ = lean_ctor_get(v_l_165_, 0);
lean_inc(v_size_196_);
v___y_188_ = v_size_196_;
goto v___jp_187_;
}
else
{
lean_object* v___x_197_; 
v___x_197_ = lean_unsigned_to_nat(0u);
v___y_188_ = v___x_197_;
goto v___jp_187_;
}
v___jp_176_:
{
lean_object* v___x_180_; lean_object* v___x_182_; 
v___x_180_ = lean_nat_add(v___y_178_, v___y_179_);
lean_dec(v___y_179_);
lean_dec(v___y_178_);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 4, v_r_150_);
lean_ctor_set(v___x_172_, 3, v_r_166_);
lean_ctor_set(v___x_172_, 2, v_v_148_);
lean_ctor_set(v___x_172_, 1, v_k_147_);
lean_ctor_set(v___x_172_, 0, v___x_180_);
v___x_182_ = v___x_172_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_k_147_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v_v_148_);
lean_ctor_set(v_reuseFailAlloc_186_, 3, v_r_166_);
lean_ctor_set(v_reuseFailAlloc_186_, 4, v_r_150_);
v___x_182_ = v_reuseFailAlloc_186_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_184_; 
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 4, v___x_182_);
lean_ctor_set(v___x_160_, 3, v___y_177_);
lean_ctor_set(v___x_160_, 2, v_v_164_);
lean_ctor_set(v___x_160_, 1, v_k_163_);
lean_ctor_set(v___x_160_, 0, v___x_175_);
v___x_184_ = v___x_160_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_k_163_);
lean_ctor_set(v_reuseFailAlloc_185_, 2, v_v_164_);
lean_ctor_set(v_reuseFailAlloc_185_, 3, v___y_177_);
lean_ctor_set(v_reuseFailAlloc_185_, 4, v___x_182_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
}
v___jp_187_:
{
lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_189_ = lean_nat_add(v___x_174_, v___y_188_);
lean_dec(v___y_188_);
lean_dec(v___x_174_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_l_165_);
lean_ctor_set(v___x_140_, 3, v_impl_143_);
lean_ctor_set(v___x_140_, 0, v___x_189_);
v___x_191_ = v___x_140_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_impl_143_);
lean_ctor_set(v_reuseFailAlloc_195_, 4, v_l_165_);
v___x_191_ = v_reuseFailAlloc_195_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_192_; 
v___x_192_ = lean_nat_add(v___x_144_, v_size_167_);
if (!lean_is_scalar(v_r_166_))
{
lean_object* v_size_193_; 
v_size_193_ = lean_ctor_get(v_r_166_, 0);
lean_inc(v_size_193_);
v___y_177_ = v___x_191_;
v___y_178_ = v___x_192_;
v___y_179_ = v_size_193_;
goto v___jp_176_;
}
else
{
lean_object* v___x_194_; 
v___x_194_ = lean_unsigned_to_nat(0u);
v___y_177_ = v___x_191_;
v___y_178_ = v___x_192_;
v___y_179_ = v___x_194_;
goto v___jp_176_;
}
}
}
}
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_208_; 
v___x_204_ = lean_nat_add(v___x_144_, v_size_145_);
v___x_205_ = lean_nat_add(v___x_204_, v_size_146_);
lean_dec(v_size_146_);
v___x_206_ = lean_nat_add(v___x_204_, v_size_162_);
lean_dec(v___x_204_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 4, v_l_149_);
lean_ctor_set(v___x_160_, 3, v_impl_143_);
lean_ctor_set(v___x_160_, 2, v_v_136_);
lean_ctor_set(v___x_160_, 1, v_k_135_);
lean_ctor_set(v___x_160_, 0, v___x_206_);
v___x_208_ = v___x_160_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_206_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_212_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_212_, 3, v_impl_143_);
lean_ctor_set(v_reuseFailAlloc_212_, 4, v_l_149_);
v___x_208_ = v_reuseFailAlloc_212_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
lean_object* v___x_210_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_r_150_);
lean_ctor_set(v___x_140_, 3, v___x_208_);
lean_ctor_set(v___x_140_, 2, v_v_148_);
lean_ctor_set(v___x_140_, 1, v_k_147_);
lean_ctor_set(v___x_140_, 0, v___x_205_);
v___x_210_ = v___x_140_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_k_147_);
lean_ctor_set(v_reuseFailAlloc_211_, 2, v_v_148_);
lean_ctor_set(v_reuseFailAlloc_211_, 3, v___x_208_);
lean_ctor_set(v_reuseFailAlloc_211_, 4, v_r_150_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
}
}
}
else
{
lean_object* v_size_219_; lean_object* v___x_220_; lean_object* v___x_222_; 
v_size_219_ = lean_ctor_get(v_impl_143_, 0);
v___x_220_ = lean_nat_add(v___x_144_, v_size_219_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 3, v_impl_143_);
lean_ctor_set(v___x_140_, 0, v___x_220_);
v___x_222_ = v___x_140_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v_impl_143_);
lean_ctor_set(v_reuseFailAlloc_223_, 4, v_r_138_);
v___x_222_ = v_reuseFailAlloc_223_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
return v___x_222_;
}
}
}
else
{
if (!lean_is_scalar(v_r_138_))
{
lean_object* v_l_224_; 
v_l_224_ = lean_ctor_get(v_r_138_, 3);
lean_inc(v_l_224_);
if (!lean_is_scalar(v_l_224_))
{
lean_object* v_r_225_; 
v_r_225_ = lean_ctor_get(v_r_138_, 4);
lean_inc(v_r_225_);
if (!lean_is_scalar(v_r_225_))
{
lean_object* v_size_226_; lean_object* v_k_227_; lean_object* v_v_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_241_; 
v_size_226_ = lean_ctor_get(v_r_138_, 0);
v_k_227_ = lean_ctor_get(v_r_138_, 1);
v_v_228_ = lean_ctor_get(v_r_138_, 2);
v_isSharedCheck_241_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_241_ == 0)
{
lean_object* v_unused_242_; lean_object* v_unused_243_; 
v_unused_242_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_242_);
v_unused_243_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_243_);
v___x_230_ = v_r_138_;
v_isShared_231_ = v_isSharedCheck_241_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_v_228_);
lean_inc(v_k_227_);
lean_inc(v_size_226_);
lean_dec(v_r_138_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_241_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v_size_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v_size_232_ = lean_ctor_get(v_l_224_, 0);
v___x_233_ = lean_nat_add(v___x_144_, v_size_226_);
lean_dec(v_size_226_);
v___x_234_ = lean_nat_add(v___x_144_, v_size_232_);
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 4, v_l_224_);
lean_ctor_set(v___x_230_, 3, v_impl_143_);
lean_ctor_set(v___x_230_, 2, v_v_136_);
lean_ctor_set(v___x_230_, 1, v_k_135_);
lean_ctor_set(v___x_230_, 0, v___x_234_);
v___x_236_ = v___x_230_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v_impl_143_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v_l_224_);
v___x_236_ = v_reuseFailAlloc_240_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_238_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_r_225_);
lean_ctor_set(v___x_140_, 3, v___x_236_);
lean_ctor_set(v___x_140_, 2, v_v_228_);
lean_ctor_set(v___x_140_, 1, v_k_227_);
lean_ctor_set(v___x_140_, 0, v___x_233_);
v___x_238_ = v___x_140_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_k_227_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v_v_228_);
lean_ctor_set(v_reuseFailAlloc_239_, 3, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_239_, 4, v_r_225_);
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
else
{
lean_object* v_k_244_; lean_object* v_v_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_268_; 
v_k_244_ = lean_ctor_get(v_r_138_, 1);
v_v_245_ = lean_ctor_get(v_r_138_, 2);
v_isSharedCheck_268_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_268_ == 0)
{
lean_object* v_unused_269_; lean_object* v_unused_270_; lean_object* v_unused_271_; 
v_unused_269_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v_r_138_, 0);
lean_dec(v_unused_271_);
v___x_247_ = v_r_138_;
v_isShared_248_ = v_isSharedCheck_268_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_v_245_);
lean_inc(v_k_244_);
lean_dec(v_r_138_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_268_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v_k_249_; lean_object* v_v_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_264_; 
v_k_249_ = lean_ctor_get(v_l_224_, 1);
v_v_250_ = lean_ctor_get(v_l_224_, 2);
v_isSharedCheck_264_ = !lean_is_exclusive(v_l_224_);
if (v_isSharedCheck_264_ == 0)
{
lean_object* v_unused_265_; lean_object* v_unused_266_; lean_object* v_unused_267_; 
v_unused_265_ = lean_ctor_get(v_l_224_, 4);
lean_dec(v_unused_265_);
v_unused_266_ = lean_ctor_get(v_l_224_, 3);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_l_224_, 0);
lean_dec(v_unused_267_);
v___x_252_ = v_l_224_;
v_isShared_253_ = v_isSharedCheck_264_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_v_250_);
lean_inc(v_k_249_);
lean_dec(v_l_224_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_264_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; lean_object* v___x_256_; 
v___x_254_ = lean_unsigned_to_nat(3u);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 4, v_r_225_);
lean_ctor_set(v___x_252_, 3, v_r_225_);
lean_ctor_set(v___x_252_, 2, v_v_136_);
lean_ctor_set(v___x_252_, 1, v_k_135_);
lean_ctor_set(v___x_252_, 0, v___x_144_);
v___x_256_ = v___x_252_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v_r_225_);
lean_ctor_set(v_reuseFailAlloc_263_, 4, v_r_225_);
v___x_256_ = v_reuseFailAlloc_263_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_258_; 
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 3, v_r_225_);
lean_ctor_set(v___x_247_, 0, v___x_144_);
v___x_258_ = v___x_247_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_244_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_245_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v_r_225_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v_r_225_);
v___x_258_ = v_reuseFailAlloc_262_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_260_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v___x_258_);
lean_ctor_set(v___x_140_, 3, v___x_256_);
lean_ctor_set(v___x_140_, 2, v_v_250_);
lean_ctor_set(v___x_140_, 1, v_k_249_);
lean_ctor_set(v___x_140_, 0, v___x_254_);
v___x_260_ = v___x_140_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v_k_249_);
lean_ctor_set(v_reuseFailAlloc_261_, 2, v_v_250_);
lean_ctor_set(v_reuseFailAlloc_261_, 3, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_261_, 4, v___x_258_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_272_; 
v_r_272_ = lean_ctor_get(v_r_138_, 4);
lean_inc(v_r_272_);
if (!lean_is_scalar(v_r_272_))
{
lean_object* v_k_273_; lean_object* v_v_274_; lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_285_; 
v_k_273_ = lean_ctor_get(v_r_138_, 1);
v_v_274_ = lean_ctor_get(v_r_138_, 2);
v_isSharedCheck_285_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_285_ == 0)
{
lean_object* v_unused_286_; lean_object* v_unused_287_; lean_object* v_unused_288_; 
v_unused_286_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_286_);
v_unused_287_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_287_);
v_unused_288_ = lean_ctor_get(v_r_138_, 0);
lean_dec(v_unused_288_);
v___x_276_ = v_r_138_;
v_isShared_277_ = v_isSharedCheck_285_;
goto v_resetjp_275_;
}
else
{
lean_inc(v_v_274_);
lean_inc(v_k_273_);
lean_dec(v_r_138_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_285_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_278_ = lean_unsigned_to_nat(3u);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 4, v_l_224_);
lean_ctor_set(v___x_276_, 2, v_v_136_);
lean_ctor_set(v___x_276_, 1, v_k_135_);
lean_ctor_set(v___x_276_, 0, v___x_144_);
v___x_280_ = v___x_276_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_284_, 3, v_l_224_);
lean_ctor_set(v_reuseFailAlloc_284_, 4, v_l_224_);
v___x_280_ = v_reuseFailAlloc_284_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
lean_object* v___x_282_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_r_272_);
lean_ctor_set(v___x_140_, 3, v___x_280_);
lean_ctor_set(v___x_140_, 2, v_v_274_);
lean_ctor_set(v___x_140_, 1, v_k_273_);
lean_ctor_set(v___x_140_, 0, v___x_278_);
v___x_282_ = v___x_140_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_278_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_k_273_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v_v_274_);
lean_ctor_set(v_reuseFailAlloc_283_, 3, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_283_, 4, v_r_272_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
else
{
lean_object* v_size_289_; lean_object* v_k_290_; lean_object* v_v_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_302_; 
v_size_289_ = lean_ctor_get(v_r_138_, 0);
v_k_290_ = lean_ctor_get(v_r_138_, 1);
v_v_291_ = lean_ctor_get(v_r_138_, 2);
v_isSharedCheck_302_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; lean_object* v_unused_304_; 
v_unused_303_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_304_);
v___x_293_ = v_r_138_;
v_isShared_294_ = v_isSharedCheck_302_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_v_291_);
lean_inc(v_k_290_);
lean_inc(v_size_289_);
lean_dec(v_r_138_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_302_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_296_; 
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v_r_272_);
v___x_296_ = v___x_293_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_size_289_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_k_290_);
lean_ctor_set(v_reuseFailAlloc_301_, 2, v_v_291_);
lean_ctor_set(v_reuseFailAlloc_301_, 3, v_r_272_);
lean_ctor_set(v_reuseFailAlloc_301_, 4, v_r_272_);
v___x_296_ = v_reuseFailAlloc_301_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_297_ = lean_unsigned_to_nat(2u);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v___x_296_);
lean_ctor_set(v___x_140_, 3, v_r_272_);
lean_ctor_set(v___x_140_, 0, v___x_297_);
v___x_299_ = v___x_140_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_300_, 3, v_r_272_);
lean_ctor_set(v_reuseFailAlloc_300_, 4, v___x_296_);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
return v___x_299_;
}
}
}
}
}
}
else
{
lean_object* v___x_306_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 3, v_r_138_);
lean_ctor_set(v___x_140_, 0, v___x_144_);
v___x_306_ = v___x_140_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v_r_138_);
lean_ctor_set(v_reuseFailAlloc_307_, 4, v_r_138_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
}
}
case 1:
{
lean_del_object(v___x_140_);
lean_dec(v_v_136_);
lean_dec(v_k_135_);
if (!lean_is_scalar(v_l_137_))
{
if (!lean_is_scalar(v_r_138_))
{
lean_object* v_size_308_; lean_object* v_k_309_; lean_object* v_v_310_; lean_object* v_l_311_; lean_object* v_r_312_; lean_object* v_size_313_; lean_object* v_k_314_; lean_object* v_v_315_; lean_object* v_l_316_; lean_object* v_r_317_; lean_object* v___x_318_; uint8_t v___x_319_; 
v_size_308_ = lean_ctor_get(v_l_137_, 0);
v_k_309_ = lean_ctor_get(v_l_137_, 1);
v_v_310_ = lean_ctor_get(v_l_137_, 2);
v_l_311_ = lean_ctor_get(v_l_137_, 3);
v_r_312_ = lean_ctor_get(v_l_137_, 4);
lean_inc(v_r_312_);
v_size_313_ = lean_ctor_get(v_r_138_, 0);
v_k_314_ = lean_ctor_get(v_r_138_, 1);
v_v_315_ = lean_ctor_get(v_r_138_, 2);
v_l_316_ = lean_ctor_get(v_r_138_, 3);
lean_inc(v_l_316_);
v_r_317_ = lean_ctor_get(v_r_138_, 4);
v___x_318_ = lean_unsigned_to_nat(1u);
v___x_319_ = lean_nat_dec_lt(v_size_308_, v_size_313_);
if (v___x_319_ == 0)
{
lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_455_; 
lean_inc(v_l_311_);
lean_inc(v_v_310_);
lean_inc(v_k_309_);
v_isSharedCheck_455_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_455_ == 0)
{
lean_object* v_unused_456_; lean_object* v_unused_457_; lean_object* v_unused_458_; lean_object* v_unused_459_; lean_object* v_unused_460_; 
v_unused_456_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_456_);
v_unused_457_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_457_);
v_unused_458_ = lean_ctor_get(v_l_137_, 2);
lean_dec(v_unused_458_);
v_unused_459_ = lean_ctor_get(v_l_137_, 1);
lean_dec(v_unused_459_);
v_unused_460_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_460_);
v___x_321_ = v_l_137_;
v_isShared_322_ = v_isSharedCheck_455_;
goto v_resetjp_320_;
}
else
{
lean_dec(v_l_137_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_455_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v_tree_324_; 
v___x_323_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_309_, v_v_310_, v_l_311_, v_r_312_);
v_tree_324_ = lean_ctor_get(v___x_323_, 2);
if (!lean_is_scalar(v_tree_324_))
{
lean_object* v_k_325_; lean_object* v_v_326_; lean_object* v_size_327_; lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
lean_inc_ref(v_tree_324_);
v_k_325_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_k_325_);
v_v_326_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_v_326_);
lean_dec_ref(v___x_323_);
v_size_327_ = lean_ctor_get(v_tree_324_, 0);
v___x_328_ = lean_unsigned_to_nat(3u);
v___x_329_ = lean_nat_mul(v___x_328_, v_size_327_);
v___x_330_ = lean_nat_dec_lt(v___x_329_, v_size_313_);
lean_dec(v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_334_; 
lean_dec(v_l_316_);
v___x_331_ = lean_nat_add(v___x_318_, v_size_327_);
v___x_332_ = lean_nat_add(v___x_331_, v_size_313_);
lean_dec(v___x_331_);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v_r_138_);
lean_ctor_set(v___x_321_, 3, v_tree_324_);
lean_ctor_set(v___x_321_, 2, v_v_326_);
lean_ctor_set(v___x_321_, 1, v_k_325_);
lean_ctor_set(v___x_321_, 0, v___x_332_);
v___x_334_ = v___x_321_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_k_325_);
lean_ctor_set(v_reuseFailAlloc_335_, 2, v_v_326_);
lean_ctor_set(v_reuseFailAlloc_335_, 3, v_tree_324_);
lean_ctor_set(v_reuseFailAlloc_335_, 4, v_r_138_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
else
{
lean_object* v___x_337_; uint8_t v_isShared_338_; uint8_t v_isSharedCheck_390_; 
lean_inc(v_r_317_);
lean_inc(v_v_315_);
lean_inc(v_k_314_);
lean_inc(v_size_313_);
v_isSharedCheck_390_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_390_ == 0)
{
lean_object* v_unused_391_; lean_object* v_unused_392_; lean_object* v_unused_393_; lean_object* v_unused_394_; lean_object* v_unused_395_; 
v_unused_391_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_391_);
v_unused_392_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_392_);
v_unused_393_ = lean_ctor_get(v_r_138_, 2);
lean_dec(v_unused_393_);
v_unused_394_ = lean_ctor_get(v_r_138_, 1);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_r_138_, 0);
lean_dec(v_unused_395_);
v___x_337_ = v_r_138_;
v_isShared_338_ = v_isSharedCheck_390_;
goto v_resetjp_336_;
}
else
{
lean_dec(v_r_138_);
v___x_337_ = lean_box(0);
v_isShared_338_ = v_isSharedCheck_390_;
goto v_resetjp_336_;
}
v_resetjp_336_:
{
lean_object* v_size_339_; lean_object* v_k_340_; lean_object* v_v_341_; lean_object* v_l_342_; lean_object* v_r_343_; lean_object* v_size_344_; lean_object* v___x_345_; lean_object* v___x_346_; uint8_t v___x_347_; 
v_size_339_ = lean_ctor_get(v_l_316_, 0);
v_k_340_ = lean_ctor_get(v_l_316_, 1);
v_v_341_ = lean_ctor_get(v_l_316_, 2);
v_l_342_ = lean_ctor_get(v_l_316_, 3);
v_r_343_ = lean_ctor_get(v_l_316_, 4);
v_size_344_ = lean_ctor_get(v_r_317_, 0);
v___x_345_ = lean_unsigned_to_nat(2u);
v___x_346_ = lean_nat_mul(v___x_345_, v_size_344_);
v___x_347_ = lean_nat_dec_lt(v_size_339_, v___x_346_);
lean_dec(v___x_346_);
if (v___x_347_ == 0)
{
lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_375_; 
lean_inc(v_r_343_);
lean_inc(v_l_342_);
lean_inc(v_v_341_);
lean_inc(v_k_340_);
v_isSharedCheck_375_ = !lean_is_exclusive(v_l_316_);
if (v_isSharedCheck_375_ == 0)
{
lean_object* v_unused_376_; lean_object* v_unused_377_; lean_object* v_unused_378_; lean_object* v_unused_379_; lean_object* v_unused_380_; 
v_unused_376_ = lean_ctor_get(v_l_316_, 4);
lean_dec(v_unused_376_);
v_unused_377_ = lean_ctor_get(v_l_316_, 3);
lean_dec(v_unused_377_);
v_unused_378_ = lean_ctor_get(v_l_316_, 2);
lean_dec(v_unused_378_);
v_unused_379_ = lean_ctor_get(v_l_316_, 1);
lean_dec(v_unused_379_);
v_unused_380_ = lean_ctor_get(v_l_316_, 0);
lean_dec(v_unused_380_);
v___x_349_ = v_l_316_;
v_isShared_350_ = v_isSharedCheck_375_;
goto v_resetjp_348_;
}
else
{
lean_dec(v_l_316_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_375_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_365_; 
v___x_351_ = lean_nat_add(v___x_318_, v_size_327_);
v___x_352_ = lean_nat_add(v___x_351_, v_size_313_);
lean_dec(v_size_313_);
if (!lean_is_scalar(v_l_342_))
{
lean_object* v_size_373_; 
v_size_373_ = lean_ctor_get(v_l_342_, 0);
lean_inc(v_size_373_);
v___y_365_ = v_size_373_;
goto v___jp_364_;
}
else
{
lean_object* v___x_374_; 
v___x_374_ = lean_unsigned_to_nat(0u);
v___y_365_ = v___x_374_;
goto v___jp_364_;
}
v___jp_353_:
{
lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_357_ = lean_nat_add(v___y_355_, v___y_356_);
lean_dec(v___y_356_);
lean_dec(v___y_355_);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 4, v_r_317_);
lean_ctor_set(v___x_349_, 3, v_r_343_);
lean_ctor_set(v___x_349_, 2, v_v_315_);
lean_ctor_set(v___x_349_, 1, v_k_314_);
lean_ctor_set(v___x_349_, 0, v___x_357_);
v___x_359_ = v___x_349_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_357_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v_r_343_);
lean_ctor_set(v_reuseFailAlloc_363_, 4, v_r_317_);
v___x_359_ = v_reuseFailAlloc_363_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
lean_object* v___x_361_; 
if (v_isShared_338_ == 0)
{
lean_ctor_set(v___x_337_, 4, v___x_359_);
lean_ctor_set(v___x_337_, 3, v___y_354_);
lean_ctor_set(v___x_337_, 2, v_v_341_);
lean_ctor_set(v___x_337_, 1, v_k_340_);
lean_ctor_set(v___x_337_, 0, v___x_352_);
v___x_361_ = v___x_337_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_k_340_);
lean_ctor_set(v_reuseFailAlloc_362_, 2, v_v_341_);
lean_ctor_set(v_reuseFailAlloc_362_, 3, v___y_354_);
lean_ctor_set(v_reuseFailAlloc_362_, 4, v___x_359_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
v___jp_364_:
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = lean_nat_add(v___x_351_, v___y_365_);
lean_dec(v___y_365_);
lean_dec(v___x_351_);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v_l_342_);
lean_ctor_set(v___x_321_, 3, v_tree_324_);
lean_ctor_set(v___x_321_, 2, v_v_326_);
lean_ctor_set(v___x_321_, 1, v_k_325_);
lean_ctor_set(v___x_321_, 0, v___x_366_);
v___x_368_ = v___x_321_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v_k_325_);
lean_ctor_set(v_reuseFailAlloc_372_, 2, v_v_326_);
lean_ctor_set(v_reuseFailAlloc_372_, 3, v_tree_324_);
lean_ctor_set(v_reuseFailAlloc_372_, 4, v_l_342_);
v___x_368_ = v_reuseFailAlloc_372_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_369_; 
v___x_369_ = lean_nat_add(v___x_318_, v_size_344_);
if (!lean_is_scalar(v_r_343_))
{
lean_object* v_size_370_; 
v_size_370_ = lean_ctor_get(v_r_343_, 0);
lean_inc(v_size_370_);
v___y_354_ = v___x_368_;
v___y_355_ = v___x_369_;
v___y_356_ = v_size_370_;
goto v___jp_353_;
}
else
{
lean_object* v___x_371_; 
v___x_371_ = lean_unsigned_to_nat(0u);
v___y_354_ = v___x_368_;
v___y_355_ = v___x_369_;
v___y_356_ = v___x_371_;
goto v___jp_353_;
}
}
}
}
}
else
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_385_; 
v___x_381_ = lean_nat_add(v___x_318_, v_size_327_);
v___x_382_ = lean_nat_add(v___x_381_, v_size_313_);
lean_dec(v_size_313_);
v___x_383_ = lean_nat_add(v___x_381_, v_size_339_);
lean_dec(v___x_381_);
if (v_isShared_338_ == 0)
{
lean_ctor_set(v___x_337_, 4, v_l_316_);
lean_ctor_set(v___x_337_, 3, v_tree_324_);
lean_ctor_set(v___x_337_, 2, v_v_326_);
lean_ctor_set(v___x_337_, 1, v_k_325_);
lean_ctor_set(v___x_337_, 0, v___x_383_);
v___x_385_ = v___x_337_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v_k_325_);
lean_ctor_set(v_reuseFailAlloc_389_, 2, v_v_326_);
lean_ctor_set(v_reuseFailAlloc_389_, 3, v_tree_324_);
lean_ctor_set(v_reuseFailAlloc_389_, 4, v_l_316_);
v___x_385_ = v_reuseFailAlloc_389_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v_r_317_);
lean_ctor_set(v___x_321_, 3, v___x_385_);
lean_ctor_set(v___x_321_, 2, v_v_315_);
lean_ctor_set(v___x_321_, 1, v_k_314_);
lean_ctor_set(v___x_321_, 0, v___x_382_);
v___x_387_ = v___x_321_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_388_, 4, v_r_317_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
}
}
else
{
lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_449_; 
lean_inc(v_r_317_);
lean_inc(v_v_315_);
lean_inc(v_k_314_);
lean_inc(v_size_313_);
v_isSharedCheck_449_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_449_ == 0)
{
lean_object* v_unused_450_; lean_object* v_unused_451_; lean_object* v_unused_452_; lean_object* v_unused_453_; lean_object* v_unused_454_; 
v_unused_450_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_450_);
v_unused_451_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_451_);
v_unused_452_ = lean_ctor_get(v_r_138_, 2);
lean_dec(v_unused_452_);
v_unused_453_ = lean_ctor_get(v_r_138_, 1);
lean_dec(v_unused_453_);
v_unused_454_ = lean_ctor_get(v_r_138_, 0);
lean_dec(v_unused_454_);
v___x_397_ = v_r_138_;
v_isShared_398_ = v_isSharedCheck_449_;
goto v_resetjp_396_;
}
else
{
lean_dec(v_r_138_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_449_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
if (!lean_is_scalar(v_l_316_))
{
if (!lean_is_scalar(v_r_317_))
{
lean_object* v_k_399_; lean_object* v_v_400_; lean_object* v_size_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_405_; 
lean_inc(v_tree_324_);
v_k_399_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_k_399_);
v_v_400_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_v_400_);
lean_dec_ref(v___x_323_);
v_size_401_ = lean_ctor_get(v_l_316_, 0);
v___x_402_ = lean_nat_add(v___x_318_, v_size_313_);
lean_dec(v_size_313_);
v___x_403_ = lean_nat_add(v___x_318_, v_size_401_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 4, v_l_316_);
lean_ctor_set(v___x_397_, 3, v_tree_324_);
lean_ctor_set(v___x_397_, 2, v_v_400_);
lean_ctor_set(v___x_397_, 1, v_k_399_);
lean_ctor_set(v___x_397_, 0, v___x_403_);
v___x_405_ = v___x_397_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_403_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_k_399_);
lean_ctor_set(v_reuseFailAlloc_409_, 2, v_v_400_);
lean_ctor_set(v_reuseFailAlloc_409_, 3, v_tree_324_);
lean_ctor_set(v_reuseFailAlloc_409_, 4, v_l_316_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_407_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v_r_317_);
lean_ctor_set(v___x_321_, 3, v___x_405_);
lean_ctor_set(v___x_321_, 2, v_v_315_);
lean_ctor_set(v___x_321_, 1, v_k_314_);
lean_ctor_set(v___x_321_, 0, v___x_402_);
v___x_407_ = v___x_321_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_408_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_408_, 3, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_408_, 4, v_r_317_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
else
{
lean_object* v_k_410_; lean_object* v_v_411_; lean_object* v_k_412_; lean_object* v_v_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_427_; 
lean_dec(v_size_313_);
v_k_410_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_k_410_);
v_v_411_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_v_411_);
lean_dec_ref(v___x_323_);
v_k_412_ = lean_ctor_get(v_l_316_, 1);
v_v_413_ = lean_ctor_get(v_l_316_, 2);
v_isSharedCheck_427_ = !lean_is_exclusive(v_l_316_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; lean_object* v_unused_429_; lean_object* v_unused_430_; 
v_unused_428_ = lean_ctor_get(v_l_316_, 4);
lean_dec(v_unused_428_);
v_unused_429_ = lean_ctor_get(v_l_316_, 3);
lean_dec(v_unused_429_);
v_unused_430_ = lean_ctor_get(v_l_316_, 0);
lean_dec(v_unused_430_);
v___x_415_ = v_l_316_;
v_isShared_416_ = v_isSharedCheck_427_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_v_413_);
lean_inc(v_k_412_);
lean_dec(v_l_316_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_427_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_417_ = lean_unsigned_to_nat(3u);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 4, v_r_317_);
lean_ctor_set(v___x_415_, 3, v_r_317_);
lean_ctor_set(v___x_415_, 2, v_v_411_);
lean_ctor_set(v___x_415_, 1, v_k_410_);
lean_ctor_set(v___x_415_, 0, v___x_318_);
v___x_419_ = v___x_415_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_k_410_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_v_411_);
lean_ctor_set(v_reuseFailAlloc_426_, 3, v_r_317_);
lean_ctor_set(v_reuseFailAlloc_426_, 4, v_r_317_);
v___x_419_ = v_reuseFailAlloc_426_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_421_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 3, v_r_317_);
lean_ctor_set(v___x_397_, 0, v___x_318_);
v___x_421_ = v___x_397_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v_r_317_);
lean_ctor_set(v_reuseFailAlloc_425_, 4, v_r_317_);
v___x_421_ = v_reuseFailAlloc_425_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
lean_object* v___x_423_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v___x_421_);
lean_ctor_set(v___x_321_, 3, v___x_419_);
lean_ctor_set(v___x_321_, 2, v_v_413_);
lean_ctor_set(v___x_321_, 1, v_k_412_);
lean_ctor_set(v___x_321_, 0, v___x_417_);
v___x_423_ = v___x_321_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_k_412_);
lean_ctor_set(v_reuseFailAlloc_424_, 2, v_v_413_);
lean_ctor_set(v_reuseFailAlloc_424_, 3, v___x_419_);
lean_ctor_set(v_reuseFailAlloc_424_, 4, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_317_))
{
lean_object* v_k_431_; lean_object* v_v_432_; lean_object* v___x_433_; lean_object* v___x_435_; 
lean_dec(v_size_313_);
v_k_431_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_k_431_);
v_v_432_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_v_432_);
lean_dec_ref(v___x_323_);
v___x_433_ = lean_unsigned_to_nat(3u);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 4, v_l_316_);
lean_ctor_set(v___x_397_, 2, v_v_432_);
lean_ctor_set(v___x_397_, 1, v_k_431_);
lean_ctor_set(v___x_397_, 0, v___x_318_);
v___x_435_ = v___x_397_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v_k_431_);
lean_ctor_set(v_reuseFailAlloc_439_, 2, v_v_432_);
lean_ctor_set(v_reuseFailAlloc_439_, 3, v_l_316_);
lean_ctor_set(v_reuseFailAlloc_439_, 4, v_l_316_);
v___x_435_ = v_reuseFailAlloc_439_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
lean_object* v___x_437_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v_r_317_);
lean_ctor_set(v___x_321_, 3, v___x_435_);
lean_ctor_set(v___x_321_, 2, v_v_315_);
lean_ctor_set(v___x_321_, 1, v_k_314_);
lean_ctor_set(v___x_321_, 0, v___x_433_);
v___x_437_ = v___x_321_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_433_);
lean_ctor_set(v_reuseFailAlloc_438_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_438_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_438_, 3, v___x_435_);
lean_ctor_set(v_reuseFailAlloc_438_, 4, v_r_317_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
else
{
lean_object* v_k_440_; lean_object* v_v_441_; lean_object* v___x_443_; 
v_k_440_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_k_440_);
v_v_441_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_v_441_);
lean_dec_ref(v___x_323_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 3, v_r_317_);
v___x_443_ = v___x_397_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_size_313_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_448_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_448_, 3, v_r_317_);
lean_ctor_set(v_reuseFailAlloc_448_, 4, v_r_317_);
v___x_443_ = v_reuseFailAlloc_448_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_444_ = lean_unsigned_to_nat(2u);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 4, v___x_443_);
lean_ctor_set(v___x_321_, 3, v_r_317_);
lean_ctor_set(v___x_321_, 2, v_v_441_);
lean_ctor_set(v___x_321_, 1, v_k_440_);
lean_ctor_set(v___x_321_, 0, v___x_444_);
v___x_446_ = v___x_321_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_444_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_k_440_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v_v_441_);
lean_ctor_set(v_reuseFailAlloc_447_, 3, v_r_317_);
lean_ctor_set(v_reuseFailAlloc_447_, 4, v___x_443_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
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
lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_604_; 
lean_inc(v_r_317_);
lean_inc(v_v_315_);
lean_inc(v_k_314_);
v_isSharedCheck_604_ = !lean_is_exclusive(v_r_138_);
if (v_isSharedCheck_604_ == 0)
{
lean_object* v_unused_605_; lean_object* v_unused_606_; lean_object* v_unused_607_; lean_object* v_unused_608_; lean_object* v_unused_609_; 
v_unused_605_ = lean_ctor_get(v_r_138_, 4);
lean_dec(v_unused_605_);
v_unused_606_ = lean_ctor_get(v_r_138_, 3);
lean_dec(v_unused_606_);
v_unused_607_ = lean_ctor_get(v_r_138_, 2);
lean_dec(v_unused_607_);
v_unused_608_ = lean_ctor_get(v_r_138_, 1);
lean_dec(v_unused_608_);
v_unused_609_ = lean_ctor_get(v_r_138_, 0);
lean_dec(v_unused_609_);
v___x_462_ = v_r_138_;
v_isShared_463_ = v_isSharedCheck_604_;
goto v_resetjp_461_;
}
else
{
lean_dec(v_r_138_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_604_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v_tree_465_; 
v___x_464_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_314_, v_v_315_, v_l_316_, v_r_317_);
v_tree_465_ = lean_ctor_get(v___x_464_, 2);
if (!lean_is_scalar(v_tree_465_))
{
lean_object* v_k_466_; lean_object* v_v_467_; lean_object* v_size_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
lean_inc_ref(v_tree_465_);
v_k_466_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_k_466_);
v_v_467_ = lean_ctor_get(v___x_464_, 1);
lean_inc(v_v_467_);
lean_dec_ref(v___x_464_);
v_size_468_ = lean_ctor_get(v_tree_465_, 0);
v___x_469_ = lean_unsigned_to_nat(3u);
v___x_470_ = lean_nat_mul(v___x_469_, v_size_468_);
v___x_471_ = lean_nat_dec_lt(v___x_470_, v_size_308_);
lean_dec(v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_475_; 
lean_dec(v_r_312_);
v___x_472_ = lean_nat_add(v___x_318_, v_size_308_);
v___x_473_ = lean_nat_add(v___x_472_, v_size_468_);
lean_dec(v___x_472_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_tree_465_);
lean_ctor_set(v___x_462_, 3, v_l_137_);
lean_ctor_set(v___x_462_, 2, v_v_467_);
lean_ctor_set(v___x_462_, 1, v_k_466_);
lean_ctor_set(v___x_462_, 0, v___x_473_);
v___x_475_ = v___x_462_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_473_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_476_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_476_, 3, v_l_137_);
lean_ctor_set(v_reuseFailAlloc_476_, 4, v_tree_465_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
return v___x_475_;
}
}
else
{
lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_533_; 
lean_inc(v_l_311_);
lean_inc(v_v_310_);
lean_inc(v_k_309_);
lean_inc(v_size_308_);
v_isSharedCheck_533_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_533_ == 0)
{
lean_object* v_unused_534_; lean_object* v_unused_535_; lean_object* v_unused_536_; lean_object* v_unused_537_; lean_object* v_unused_538_; 
v_unused_534_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_534_);
v_unused_535_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_l_137_, 2);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_l_137_, 1);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_538_);
v___x_478_ = v_l_137_;
v_isShared_479_ = v_isSharedCheck_533_;
goto v_resetjp_477_;
}
else
{
lean_dec(v_l_137_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_533_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v_size_480_; lean_object* v_size_481_; lean_object* v_k_482_; lean_object* v_v_483_; lean_object* v_l_484_; lean_object* v_r_485_; lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v___x_488_; 
v_size_480_ = lean_ctor_get(v_l_311_, 0);
v_size_481_ = lean_ctor_get(v_r_312_, 0);
v_k_482_ = lean_ctor_get(v_r_312_, 1);
v_v_483_ = lean_ctor_get(v_r_312_, 2);
v_l_484_ = lean_ctor_get(v_r_312_, 3);
v_r_485_ = lean_ctor_get(v_r_312_, 4);
v___x_486_ = lean_unsigned_to_nat(2u);
v___x_487_ = lean_nat_mul(v___x_486_, v_size_480_);
v___x_488_ = lean_nat_dec_lt(v_size_481_, v___x_487_);
lean_dec(v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_517_; 
lean_inc(v_r_485_);
lean_inc(v_l_484_);
lean_inc(v_v_483_);
lean_inc(v_k_482_);
v_isSharedCheck_517_ = !lean_is_exclusive(v_r_312_);
if (v_isSharedCheck_517_ == 0)
{
lean_object* v_unused_518_; lean_object* v_unused_519_; lean_object* v_unused_520_; lean_object* v_unused_521_; lean_object* v_unused_522_; 
v_unused_518_ = lean_ctor_get(v_r_312_, 4);
lean_dec(v_unused_518_);
v_unused_519_ = lean_ctor_get(v_r_312_, 3);
lean_dec(v_unused_519_);
v_unused_520_ = lean_ctor_get(v_r_312_, 2);
lean_dec(v_unused_520_);
v_unused_521_ = lean_ctor_get(v_r_312_, 1);
lean_dec(v_unused_521_);
v_unused_522_ = lean_ctor_get(v_r_312_, 0);
lean_dec(v_unused_522_);
v___x_490_ = v_r_312_;
v_isShared_491_ = v_isSharedCheck_517_;
goto v_resetjp_489_;
}
else
{
lean_dec(v_r_312_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_517_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___y_497_; lean_object* v___x_505_; lean_object* v___y_507_; 
v___x_492_ = lean_nat_add(v___x_318_, v_size_308_);
lean_dec(v_size_308_);
v___x_493_ = lean_nat_add(v___x_492_, v_size_468_);
lean_dec(v___x_492_);
v___x_505_ = lean_nat_add(v___x_318_, v_size_480_);
if (!lean_is_scalar(v_l_484_))
{
lean_object* v_size_515_; 
v_size_515_ = lean_ctor_get(v_l_484_, 0);
lean_inc(v_size_515_);
v___y_507_ = v_size_515_;
goto v___jp_506_;
}
else
{
lean_object* v___x_516_; 
v___x_516_ = lean_unsigned_to_nat(0u);
v___y_507_ = v___x_516_;
goto v___jp_506_;
}
v___jp_494_:
{
lean_object* v___x_498_; lean_object* v___x_500_; 
v___x_498_ = lean_nat_add(v___y_495_, v___y_497_);
lean_dec(v___y_497_);
lean_dec(v___y_495_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 4, v_tree_465_);
lean_ctor_set(v___x_490_, 3, v_r_485_);
lean_ctor_set(v___x_490_, 2, v_v_467_);
lean_ctor_set(v___x_490_, 1, v_k_466_);
lean_ctor_set(v___x_490_, 0, v___x_498_);
v___x_500_ = v___x_490_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_498_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_504_, 3, v_r_485_);
lean_ctor_set(v_reuseFailAlloc_504_, 4, v_tree_465_);
v___x_500_ = v_reuseFailAlloc_504_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
lean_object* v___x_502_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v___x_500_);
lean_ctor_set(v___x_462_, 3, v___y_496_);
lean_ctor_set(v___x_462_, 2, v_v_483_);
lean_ctor_set(v___x_462_, 1, v_k_482_);
lean_ctor_set(v___x_462_, 0, v___x_493_);
v___x_502_ = v___x_462_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_493_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_k_482_);
lean_ctor_set(v_reuseFailAlloc_503_, 2, v_v_483_);
lean_ctor_set(v_reuseFailAlloc_503_, 3, v___y_496_);
lean_ctor_set(v_reuseFailAlloc_503_, 4, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
v___jp_506_:
{
lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_508_ = lean_nat_add(v___x_505_, v___y_507_);
lean_dec(v___y_507_);
lean_dec(v___x_505_);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 4, v_l_484_);
lean_ctor_set(v___x_478_, 0, v___x_508_);
v___x_510_ = v___x_478_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v_k_309_);
lean_ctor_set(v_reuseFailAlloc_514_, 2, v_v_310_);
lean_ctor_set(v_reuseFailAlloc_514_, 3, v_l_311_);
lean_ctor_set(v_reuseFailAlloc_514_, 4, v_l_484_);
v___x_510_ = v_reuseFailAlloc_514_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; 
v___x_511_ = lean_nat_add(v___x_318_, v_size_468_);
if (!lean_is_scalar(v_r_485_))
{
lean_object* v_size_512_; 
v_size_512_ = lean_ctor_get(v_r_485_, 0);
lean_inc(v_size_512_);
v___y_495_ = v___x_511_;
v___y_496_ = v___x_510_;
v___y_497_ = v_size_512_;
goto v___jp_494_;
}
else
{
lean_object* v___x_513_; 
v___x_513_ = lean_unsigned_to_nat(0u);
v___y_495_ = v___x_511_;
v___y_496_ = v___x_510_;
v___y_497_ = v___x_513_;
goto v___jp_494_;
}
}
}
}
}
else
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_523_ = lean_nat_add(v___x_318_, v_size_308_);
lean_dec(v_size_308_);
v___x_524_ = lean_nat_add(v___x_523_, v_size_468_);
lean_dec(v___x_523_);
v___x_525_ = lean_nat_add(v___x_318_, v_size_468_);
v___x_526_ = lean_nat_add(v___x_525_, v_size_481_);
lean_dec(v___x_525_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_tree_465_);
lean_ctor_set(v___x_462_, 3, v_r_312_);
lean_ctor_set(v___x_462_, 2, v_v_467_);
lean_ctor_set(v___x_462_, 1, v_k_466_);
lean_ctor_set(v___x_462_, 0, v___x_526_);
v___x_528_ = v___x_462_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_532_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_532_, 3, v_r_312_);
lean_ctor_set(v_reuseFailAlloc_532_, 4, v_tree_465_);
v___x_528_ = v_reuseFailAlloc_532_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
lean_object* v___x_530_; 
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 4, v___x_528_);
lean_ctor_set(v___x_478_, 0, v___x_524_);
v___x_530_ = v___x_478_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v___x_524_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_k_309_);
lean_ctor_set(v_reuseFailAlloc_531_, 2, v_v_310_);
lean_ctor_set(v_reuseFailAlloc_531_, 3, v_l_311_);
lean_ctor_set(v_reuseFailAlloc_531_, 4, v___x_528_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
return v___x_530_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_311_))
{
lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_562_; 
lean_inc_ref(v_l_311_);
lean_inc(v_v_310_);
lean_inc(v_k_309_);
lean_inc(v_size_308_);
v_isSharedCheck_562_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; lean_object* v_unused_564_; lean_object* v_unused_565_; lean_object* v_unused_566_; lean_object* v_unused_567_; 
v_unused_563_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v_l_137_, 2);
lean_dec(v_unused_565_);
v_unused_566_ = lean_ctor_get(v_l_137_, 1);
lean_dec(v_unused_566_);
v_unused_567_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_567_);
v___x_540_ = v_l_137_;
v_isShared_541_ = v_isSharedCheck_562_;
goto v_resetjp_539_;
}
else
{
lean_dec(v_l_137_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_562_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
if (!lean_is_scalar(v_r_312_))
{
lean_object* v_k_542_; lean_object* v_v_543_; lean_object* v_size_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_548_; 
lean_inc(v_tree_465_);
v_k_542_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_k_542_);
v_v_543_ = lean_ctor_get(v___x_464_, 1);
lean_inc(v_v_543_);
lean_dec_ref(v___x_464_);
v_size_544_ = lean_ctor_get(v_r_312_, 0);
v___x_545_ = lean_nat_add(v___x_318_, v_size_308_);
lean_dec(v_size_308_);
v___x_546_ = lean_nat_add(v___x_318_, v_size_544_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_tree_465_);
lean_ctor_set(v___x_462_, 3, v_r_312_);
lean_ctor_set(v___x_462_, 2, v_v_543_);
lean_ctor_set(v___x_462_, 1, v_k_542_);
lean_ctor_set(v___x_462_, 0, v___x_546_);
v___x_548_ = v___x_462_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_k_542_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_552_, 3, v_r_312_);
lean_ctor_set(v_reuseFailAlloc_552_, 4, v_tree_465_);
v___x_548_ = v_reuseFailAlloc_552_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_550_; 
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 4, v___x_548_);
lean_ctor_set(v___x_540_, 0, v___x_545_);
v___x_550_ = v___x_540_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_k_309_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_v_310_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v_l_311_);
lean_ctor_set(v_reuseFailAlloc_551_, 4, v___x_548_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
else
{
lean_object* v_k_553_; lean_object* v_v_554_; lean_object* v___x_555_; lean_object* v___x_557_; 
lean_dec(v_size_308_);
v_k_553_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_k_553_);
v_v_554_ = lean_ctor_get(v___x_464_, 1);
lean_inc(v_v_554_);
lean_dec_ref(v___x_464_);
v___x_555_ = lean_unsigned_to_nat(3u);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_r_312_);
lean_ctor_set(v___x_462_, 3, v_r_312_);
lean_ctor_set(v___x_462_, 2, v_v_554_);
lean_ctor_set(v___x_462_, 1, v_k_553_);
lean_ctor_set(v___x_462_, 0, v___x_318_);
v___x_557_ = v___x_462_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_k_553_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_v_554_);
lean_ctor_set(v_reuseFailAlloc_561_, 3, v_r_312_);
lean_ctor_set(v_reuseFailAlloc_561_, 4, v_r_312_);
v___x_557_ = v_reuseFailAlloc_561_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_559_; 
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 4, v___x_557_);
lean_ctor_set(v___x_540_, 0, v___x_555_);
v___x_559_ = v___x_540_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_555_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_k_309_);
lean_ctor_set(v_reuseFailAlloc_560_, 2, v_v_310_);
lean_ctor_set(v_reuseFailAlloc_560_, 3, v_l_311_);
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
else
{
if (!lean_is_scalar(v_r_312_))
{
lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_592_; 
lean_inc(v_l_311_);
lean_inc(v_v_310_);
lean_inc(v_k_309_);
v_isSharedCheck_592_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_592_ == 0)
{
lean_object* v_unused_593_; lean_object* v_unused_594_; lean_object* v_unused_595_; lean_object* v_unused_596_; lean_object* v_unused_597_; 
v_unused_593_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_593_);
v_unused_594_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_594_);
v_unused_595_ = lean_ctor_get(v_l_137_, 2);
lean_dec(v_unused_595_);
v_unused_596_ = lean_ctor_get(v_l_137_, 1);
lean_dec(v_unused_596_);
v_unused_597_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_597_);
v___x_569_ = v_l_137_;
v_isShared_570_ = v_isSharedCheck_592_;
goto v_resetjp_568_;
}
else
{
lean_dec(v_l_137_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_592_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v_k_571_; lean_object* v_v_572_; lean_object* v_k_573_; lean_object* v_v_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_588_; 
v_k_571_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_k_571_);
v_v_572_ = lean_ctor_get(v___x_464_, 1);
lean_inc(v_v_572_);
lean_dec_ref(v___x_464_);
v_k_573_ = lean_ctor_get(v_r_312_, 1);
v_v_574_ = lean_ctor_get(v_r_312_, 2);
v_isSharedCheck_588_ = !lean_is_exclusive(v_r_312_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; lean_object* v_unused_590_; lean_object* v_unused_591_; 
v_unused_589_ = lean_ctor_get(v_r_312_, 4);
lean_dec(v_unused_589_);
v_unused_590_ = lean_ctor_get(v_r_312_, 3);
lean_dec(v_unused_590_);
v_unused_591_ = lean_ctor_get(v_r_312_, 0);
lean_dec(v_unused_591_);
v___x_576_ = v_r_312_;
v_isShared_577_ = v_isSharedCheck_588_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_v_574_);
lean_inc(v_k_573_);
lean_dec(v_r_312_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_588_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_578_; lean_object* v___x_580_; 
v___x_578_ = lean_unsigned_to_nat(3u);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 4, v_l_311_);
lean_ctor_set(v___x_576_, 3, v_l_311_);
lean_ctor_set(v___x_576_, 2, v_v_310_);
lean_ctor_set(v___x_576_, 1, v_k_309_);
lean_ctor_set(v___x_576_, 0, v___x_318_);
v___x_580_ = v___x_576_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_k_309_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_v_310_);
lean_ctor_set(v_reuseFailAlloc_587_, 3, v_l_311_);
lean_ctor_set(v_reuseFailAlloc_587_, 4, v_l_311_);
v___x_580_ = v_reuseFailAlloc_587_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_582_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_l_311_);
lean_ctor_set(v___x_462_, 3, v_l_311_);
lean_ctor_set(v___x_462_, 2, v_v_572_);
lean_ctor_set(v___x_462_, 1, v_k_571_);
lean_ctor_set(v___x_462_, 0, v___x_318_);
v___x_582_ = v___x_462_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_k_571_);
lean_ctor_set(v_reuseFailAlloc_586_, 2, v_v_572_);
lean_ctor_set(v_reuseFailAlloc_586_, 3, v_l_311_);
lean_ctor_set(v_reuseFailAlloc_586_, 4, v_l_311_);
v___x_582_ = v_reuseFailAlloc_586_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_584_; 
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 4, v___x_582_);
lean_ctor_set(v___x_569_, 3, v___x_580_);
lean_ctor_set(v___x_569_, 2, v_v_574_);
lean_ctor_set(v___x_569_, 1, v_k_573_);
lean_ctor_set(v___x_569_, 0, v___x_578_);
v___x_584_ = v___x_569_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_k_573_);
lean_ctor_set(v_reuseFailAlloc_585_, 2, v_v_574_);
lean_ctor_set(v_reuseFailAlloc_585_, 3, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_585_, 4, v___x_582_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
}
}
}
else
{
lean_object* v_k_598_; lean_object* v_v_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v_k_598_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_k_598_);
v_v_599_ = lean_ctor_get(v___x_464_, 1);
lean_inc(v_v_599_);
lean_dec_ref(v___x_464_);
v___x_600_ = lean_unsigned_to_nat(2u);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 4, v_r_312_);
lean_ctor_set(v___x_462_, 3, v_l_137_);
lean_ctor_set(v___x_462_, 2, v_v_599_);
lean_ctor_set(v___x_462_, 1, v_k_598_);
lean_ctor_set(v___x_462_, 0, v___x_600_);
v___x_602_ = v___x_462_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_603_, 3, v_l_137_);
lean_ctor_set(v_reuseFailAlloc_603_, 4, v_r_312_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
}
}
}
}
else
{
return v_l_137_;
}
}
else
{
return v_r_138_;
}
}
case 2:
{
lean_object* v_impl_610_; lean_object* v___x_611_; 
v_impl_610_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_133_, v_r_138_);
v___x_611_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_610_))
{
if (!lean_is_scalar(v_l_137_))
{
lean_object* v_size_612_; lean_object* v_size_613_; lean_object* v_k_614_; lean_object* v_v_615_; lean_object* v_l_616_; lean_object* v_r_617_; lean_object* v___x_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v_size_612_ = lean_ctor_get(v_impl_610_, 0);
v_size_613_ = lean_ctor_get(v_l_137_, 0);
v_k_614_ = lean_ctor_get(v_l_137_, 1);
v_v_615_ = lean_ctor_get(v_l_137_, 2);
v_l_616_ = lean_ctor_get(v_l_137_, 3);
v_r_617_ = lean_ctor_get(v_l_137_, 4);
lean_inc(v_r_617_);
v___x_618_ = lean_unsigned_to_nat(3u);
v___x_619_ = lean_nat_mul(v___x_618_, v_size_612_);
v___x_620_ = lean_nat_dec_lt(v___x_619_, v_size_613_);
lean_dec(v___x_619_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_624_; 
lean_dec(v_r_617_);
v___x_621_ = lean_nat_add(v___x_611_, v_size_613_);
v___x_622_ = lean_nat_add(v___x_621_, v_size_612_);
lean_dec(v___x_621_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_impl_610_);
lean_ctor_set(v___x_140_, 0, v___x_622_);
v___x_624_ = v___x_140_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_625_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_625_, 3, v_l_137_);
lean_ctor_set(v_reuseFailAlloc_625_, 4, v_impl_610_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
else
{
lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_682_; 
lean_inc(v_l_616_);
lean_inc(v_v_615_);
lean_inc(v_k_614_);
lean_inc(v_size_613_);
v_isSharedCheck_682_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_682_ == 0)
{
lean_object* v_unused_683_; lean_object* v_unused_684_; lean_object* v_unused_685_; lean_object* v_unused_686_; lean_object* v_unused_687_; 
v_unused_683_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_683_);
v_unused_684_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_684_);
v_unused_685_ = lean_ctor_get(v_l_137_, 2);
lean_dec(v_unused_685_);
v_unused_686_ = lean_ctor_get(v_l_137_, 1);
lean_dec(v_unused_686_);
v_unused_687_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_687_);
v___x_627_ = v_l_137_;
v_isShared_628_ = v_isSharedCheck_682_;
goto v_resetjp_626_;
}
else
{
lean_dec(v_l_137_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_682_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v_size_629_; lean_object* v_size_630_; lean_object* v_k_631_; lean_object* v_v_632_; lean_object* v_l_633_; lean_object* v_r_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v_size_629_ = lean_ctor_get(v_l_616_, 0);
v_size_630_ = lean_ctor_get(v_r_617_, 0);
v_k_631_ = lean_ctor_get(v_r_617_, 1);
v_v_632_ = lean_ctor_get(v_r_617_, 2);
v_l_633_ = lean_ctor_get(v_r_617_, 3);
v_r_634_ = lean_ctor_get(v_r_617_, 4);
v___x_635_ = lean_unsigned_to_nat(2u);
v___x_636_ = lean_nat_mul(v___x_635_, v_size_629_);
v___x_637_ = lean_nat_dec_lt(v_size_630_, v___x_636_);
lean_dec(v___x_636_);
if (v___x_637_ == 0)
{
lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_666_; 
lean_inc(v_r_634_);
lean_inc(v_l_633_);
lean_inc(v_v_632_);
lean_inc(v_k_631_);
v_isSharedCheck_666_ = !lean_is_exclusive(v_r_617_);
if (v_isSharedCheck_666_ == 0)
{
lean_object* v_unused_667_; lean_object* v_unused_668_; lean_object* v_unused_669_; lean_object* v_unused_670_; lean_object* v_unused_671_; 
v_unused_667_ = lean_ctor_get(v_r_617_, 4);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_r_617_, 3);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_r_617_, 2);
lean_dec(v_unused_669_);
v_unused_670_ = lean_ctor_get(v_r_617_, 1);
lean_dec(v_unused_670_);
v_unused_671_ = lean_ctor_get(v_r_617_, 0);
lean_dec(v_unused_671_);
v___x_639_ = v_r_617_;
v_isShared_640_ = v_isSharedCheck_666_;
goto v_resetjp_638_;
}
else
{
lean_dec(v_r_617_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_666_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___x_654_; lean_object* v___y_656_; 
v___x_641_ = lean_nat_add(v___x_611_, v_size_613_);
lean_dec(v_size_613_);
v___x_642_ = lean_nat_add(v___x_641_, v_size_612_);
lean_dec(v___x_641_);
v___x_654_ = lean_nat_add(v___x_611_, v_size_629_);
if (!lean_is_scalar(v_l_633_))
{
lean_object* v_size_664_; 
v_size_664_ = lean_ctor_get(v_l_633_, 0);
lean_inc(v_size_664_);
v___y_656_ = v_size_664_;
goto v___jp_655_;
}
else
{
lean_object* v___x_665_; 
v___x_665_ = lean_unsigned_to_nat(0u);
v___y_656_ = v___x_665_;
goto v___jp_655_;
}
v___jp_643_:
{
lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_647_ = lean_nat_add(v___y_645_, v___y_646_);
lean_dec(v___y_646_);
lean_dec(v___y_645_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v_impl_610_);
lean_ctor_set(v___x_639_, 3, v_r_634_);
lean_ctor_set(v___x_639_, 2, v_v_136_);
lean_ctor_set(v___x_639_, 1, v_k_135_);
lean_ctor_set(v___x_639_, 0, v___x_647_);
v___x_649_ = v___x_639_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_653_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_653_, 3, v_r_634_);
lean_ctor_set(v_reuseFailAlloc_653_, 4, v_impl_610_);
v___x_649_ = v_reuseFailAlloc_653_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
lean_object* v___x_651_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 4, v___x_649_);
lean_ctor_set(v___x_627_, 3, v___y_644_);
lean_ctor_set(v___x_627_, 2, v_v_632_);
lean_ctor_set(v___x_627_, 1, v_k_631_);
lean_ctor_set(v___x_627_, 0, v___x_642_);
v___x_651_ = v___x_627_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_k_631_);
lean_ctor_set(v_reuseFailAlloc_652_, 2, v_v_632_);
lean_ctor_set(v_reuseFailAlloc_652_, 3, v___y_644_);
lean_ctor_set(v_reuseFailAlloc_652_, 4, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
v___jp_655_:
{
lean_object* v___x_657_; lean_object* v___x_659_; 
v___x_657_ = lean_nat_add(v___x_654_, v___y_656_);
lean_dec(v___y_656_);
lean_dec(v___x_654_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_l_633_);
lean_ctor_set(v___x_140_, 3, v_l_616_);
lean_ctor_set(v___x_140_, 2, v_v_615_);
lean_ctor_set(v___x_140_, 1, v_k_614_);
lean_ctor_set(v___x_140_, 0, v___x_657_);
v___x_659_ = v___x_140_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_k_614_);
lean_ctor_set(v_reuseFailAlloc_663_, 2, v_v_615_);
lean_ctor_set(v_reuseFailAlloc_663_, 3, v_l_616_);
lean_ctor_set(v_reuseFailAlloc_663_, 4, v_l_633_);
v___x_659_ = v_reuseFailAlloc_663_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; 
v___x_660_ = lean_nat_add(v___x_611_, v_size_612_);
if (!lean_is_scalar(v_r_634_))
{
lean_object* v_size_661_; 
v_size_661_ = lean_ctor_get(v_r_634_, 0);
lean_inc(v_size_661_);
v___y_644_ = v___x_659_;
v___y_645_ = v___x_660_;
v___y_646_ = v_size_661_;
goto v___jp_643_;
}
else
{
lean_object* v___x_662_; 
v___x_662_ = lean_unsigned_to_nat(0u);
v___y_644_ = v___x_659_;
v___y_645_ = v___x_660_;
v___y_646_ = v___x_662_;
goto v___jp_643_;
}
}
}
}
}
else
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_672_ = lean_nat_add(v___x_611_, v_size_613_);
lean_dec(v_size_613_);
v___x_673_ = lean_nat_add(v___x_672_, v_size_612_);
lean_dec(v___x_672_);
v___x_674_ = lean_nat_add(v___x_611_, v_size_612_);
v___x_675_ = lean_nat_add(v___x_674_, v_size_630_);
lean_dec(v___x_674_);
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 4, v_impl_610_);
lean_ctor_set(v___x_627_, 3, v_r_617_);
lean_ctor_set(v___x_627_, 2, v_v_136_);
lean_ctor_set(v___x_627_, 1, v_k_135_);
lean_ctor_set(v___x_627_, 0, v___x_675_);
v___x_677_ = v___x_627_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_675_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_681_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_681_, 3, v_r_617_);
lean_ctor_set(v_reuseFailAlloc_681_, 4, v_impl_610_);
v___x_677_ = v_reuseFailAlloc_681_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_679_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v___x_677_);
lean_ctor_set(v___x_140_, 3, v_l_616_);
lean_ctor_set(v___x_140_, 2, v_v_615_);
lean_ctor_set(v___x_140_, 1, v_k_614_);
lean_ctor_set(v___x_140_, 0, v___x_673_);
v___x_679_ = v___x_140_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_673_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_k_614_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_v_615_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v_l_616_);
lean_ctor_set(v_reuseFailAlloc_680_, 4, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
}
}
else
{
lean_object* v_size_688_; lean_object* v___x_689_; lean_object* v___x_691_; 
v_size_688_ = lean_ctor_get(v_impl_610_, 0);
v___x_689_ = lean_nat_add(v___x_611_, v_size_688_);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_impl_610_);
lean_ctor_set(v___x_140_, 0, v___x_689_);
v___x_691_ = v___x_140_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_l_137_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_impl_610_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
else
{
if (!lean_is_scalar(v_l_137_))
{
lean_object* v_l_693_; 
v_l_693_ = lean_ctor_get(v_l_137_, 3);
if (!lean_is_scalar(v_l_693_))
{
lean_object* v_r_694_; 
lean_inc_ref(v_l_693_);
v_r_694_ = lean_ctor_get(v_l_137_, 4);
lean_inc(v_r_694_);
if (!lean_is_scalar(v_r_694_))
{
lean_object* v_size_695_; lean_object* v_k_696_; lean_object* v_v_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_710_; 
v_size_695_ = lean_ctor_get(v_l_137_, 0);
v_k_696_ = lean_ctor_get(v_l_137_, 1);
v_v_697_ = lean_ctor_get(v_l_137_, 2);
v_isSharedCheck_710_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_710_ == 0)
{
lean_object* v_unused_711_; lean_object* v_unused_712_; 
v_unused_711_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_711_);
v_unused_712_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_712_);
v___x_699_ = v_l_137_;
v_isShared_700_ = v_isSharedCheck_710_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_v_697_);
lean_inc(v_k_696_);
lean_inc(v_size_695_);
lean_dec(v_l_137_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_710_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v_size_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_705_; 
v_size_701_ = lean_ctor_get(v_r_694_, 0);
v___x_702_ = lean_nat_add(v___x_611_, v_size_695_);
lean_dec(v_size_695_);
v___x_703_ = lean_nat_add(v___x_611_, v_size_701_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 4, v_impl_610_);
lean_ctor_set(v___x_699_, 3, v_r_694_);
lean_ctor_set(v___x_699_, 2, v_v_136_);
lean_ctor_set(v___x_699_, 1, v_k_135_);
lean_ctor_set(v___x_699_, 0, v___x_703_);
v___x_705_ = v___x_699_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_703_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v_r_694_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v_impl_610_);
v___x_705_ = v_reuseFailAlloc_709_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
lean_object* v___x_707_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v___x_705_);
lean_ctor_set(v___x_140_, 3, v_l_693_);
lean_ctor_set(v___x_140_, 2, v_v_697_);
lean_ctor_set(v___x_140_, 1, v_k_696_);
lean_ctor_set(v___x_140_, 0, v___x_702_);
v___x_707_ = v___x_140_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___x_702_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v_k_696_);
lean_ctor_set(v_reuseFailAlloc_708_, 2, v_v_697_);
lean_ctor_set(v_reuseFailAlloc_708_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_708_, 4, v___x_705_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
}
else
{
lean_object* v_k_713_; lean_object* v_v_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_725_; 
v_k_713_ = lean_ctor_get(v_l_137_, 1);
v_v_714_ = lean_ctor_get(v_l_137_, 2);
v_isSharedCheck_725_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_725_ == 0)
{
lean_object* v_unused_726_; lean_object* v_unused_727_; lean_object* v_unused_728_; 
v_unused_726_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_728_);
v___x_716_ = v_l_137_;
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_v_714_);
lean_inc(v_k_713_);
lean_dec(v_l_137_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_718_ = lean_unsigned_to_nat(3u);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 3, v_r_694_);
lean_ctor_set(v___x_716_, 2, v_v_136_);
lean_ctor_set(v___x_716_, 1, v_k_135_);
lean_ctor_set(v___x_716_, 0, v___x_611_);
v___x_720_ = v___x_716_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_724_, 3, v_r_694_);
lean_ctor_set(v_reuseFailAlloc_724_, 4, v_r_694_);
v___x_720_ = v_reuseFailAlloc_724_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_722_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v___x_720_);
lean_ctor_set(v___x_140_, 3, v_l_693_);
lean_ctor_set(v___x_140_, 2, v_v_714_);
lean_ctor_set(v___x_140_, 1, v_k_713_);
lean_ctor_set(v___x_140_, 0, v___x_718_);
v___x_722_ = v___x_140_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_713_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_714_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v___x_720_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
}
else
{
lean_object* v_r_729_; 
v_r_729_ = lean_ctor_get(v_l_137_, 4);
lean_inc(v_r_729_);
if (!lean_is_scalar(v_r_729_))
{
lean_object* v_k_730_; lean_object* v_v_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_754_; 
lean_inc(v_l_693_);
v_k_730_ = lean_ctor_get(v_l_137_, 1);
v_v_731_ = lean_ctor_get(v_l_137_, 2);
v_isSharedCheck_754_ = !lean_is_exclusive(v_l_137_);
if (v_isSharedCheck_754_ == 0)
{
lean_object* v_unused_755_; lean_object* v_unused_756_; lean_object* v_unused_757_; 
v_unused_755_ = lean_ctor_get(v_l_137_, 4);
lean_dec(v_unused_755_);
v_unused_756_ = lean_ctor_get(v_l_137_, 3);
lean_dec(v_unused_756_);
v_unused_757_ = lean_ctor_get(v_l_137_, 0);
lean_dec(v_unused_757_);
v___x_733_ = v_l_137_;
v_isShared_734_ = v_isSharedCheck_754_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_v_731_);
lean_inc(v_k_730_);
lean_dec(v_l_137_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_754_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v_k_735_; lean_object* v_v_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_750_; 
v_k_735_ = lean_ctor_get(v_r_729_, 1);
v_v_736_ = lean_ctor_get(v_r_729_, 2);
v_isSharedCheck_750_ = !lean_is_exclusive(v_r_729_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; lean_object* v_unused_752_; lean_object* v_unused_753_; 
v_unused_751_ = lean_ctor_get(v_r_729_, 4);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_r_729_, 3);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_r_729_, 0);
lean_dec(v_unused_753_);
v___x_738_ = v_r_729_;
v_isShared_739_ = v_isSharedCheck_750_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_v_736_);
lean_inc(v_k_735_);
lean_dec(v_r_729_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_750_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_740_; lean_object* v___x_742_; 
v___x_740_ = lean_unsigned_to_nat(3u);
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 4, v_l_693_);
lean_ctor_set(v___x_738_, 3, v_l_693_);
lean_ctor_set(v___x_738_, 2, v_v_731_);
lean_ctor_set(v___x_738_, 1, v_k_730_);
lean_ctor_set(v___x_738_, 0, v___x_611_);
v___x_742_ = v___x_738_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_k_730_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_v_731_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v_l_693_);
v___x_742_ = v_reuseFailAlloc_749_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_744_; 
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 4, v_l_693_);
lean_ctor_set(v___x_733_, 2, v_v_136_);
lean_ctor_set(v___x_733_, 1, v_k_135_);
lean_ctor_set(v___x_733_, 0, v___x_611_);
v___x_744_ = v___x_733_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_748_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_748_, 3, v_l_693_);
lean_ctor_set(v_reuseFailAlloc_748_, 4, v_l_693_);
v___x_744_ = v_reuseFailAlloc_748_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
lean_object* v___x_746_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v___x_744_);
lean_ctor_set(v___x_140_, 3, v___x_742_);
lean_ctor_set(v___x_140_, 2, v_v_736_);
lean_ctor_set(v___x_140_, 1, v_k_735_);
lean_ctor_set(v___x_140_, 0, v___x_740_);
v___x_746_ = v___x_140_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_k_735_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_v_736_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v___x_742_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v___x_744_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
}
}
}
else
{
lean_object* v___x_758_; lean_object* v___x_760_; 
v___x_758_ = lean_unsigned_to_nat(2u);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_r_729_);
lean_ctor_set(v___x_140_, 0, v___x_758_);
v___x_760_ = v___x_140_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v_l_137_);
lean_ctor_set(v_reuseFailAlloc_761_, 4, v_r_729_);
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
else
{
lean_object* v___x_763_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_l_137_);
lean_ctor_set(v___x_140_, 0, v___x_611_);
v___x_763_ = v___x_140_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_l_137_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_l_137_);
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
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_134_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg___boxed(lean_object* v_k_767_, lean_object* v_t_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_767_, v_t_768_);
lean_dec(v_k_767_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement(lean_object* v_m_770_, lean_object* v_x_771_){
_start:
{
lean_object* v_snd_772_; 
v_snd_772_ = lean_ctor_get(v_x_771_, 1);
if (!lean_is_scalar(v_snd_772_))
{
lean_object* v_fst_775_; lean_object* v_val_776_; lean_object* v___x_777_; 
lean_inc_ref(v_snd_772_);
v_fst_775_ = lean_ctor_get(v_x_771_, 0);
lean_inc(v_fst_775_);
lean_dec_ref(v_x_771_);
v_val_776_ = lean_ctor_get(v_snd_772_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v_snd_772_, 1);
v___x_777_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_775_, v_val_776_, v_m_770_);
return v___x_777_;
}
else
{
lean_object* v_fst_773_; lean_object* v___x_774_; 
v_fst_773_ = lean_ctor_get(v_x_771_, 0);
lean_inc(v_fst_773_);
lean_dec_ref(v_x_771_);
v___x_774_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_fst_773_, v_m_770_);
lean_dec(v_fst_773_);
return v___x_774_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0(lean_object* v_00_u03b2_778_, lean_object* v_k_779_, lean_object* v_t_780_, lean_object* v_h_781_){
_start:
{
lean_object* v___x_782_; 
v___x_782_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___redArg(v_k_779_, v_t_780_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0___boxed(lean_object* v_00_u03b2_783_, lean_object* v_k_784_, lean_object* v_t_785_, lean_object* v_h_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement_spec__0(v_00_u03b2_783_, v_k_784_, v_t_785_, v_h_786_);
lean_dec(v_k_784_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_(lean_object* v_es_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = lean_array_mk(v_es_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_790_, size_t v_i_791_, size_t v_stop_792_, lean_object* v_b_793_){
_start:
{
uint8_t v___x_794_; 
v___x_794_ = lean_usize_dec_eq(v_i_791_, v_stop_792_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; size_t v___x_797_; size_t v___x_798_; 
v___x_795_ = lean_array_uget_borrowed(v_as_790_, v_i_791_);
lean_inc(v___x_795_);
v___x_796_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_insertReplacement(v_b_793_, v___x_795_);
v___x_797_ = ((size_t)1ULL);
v___x_798_ = lean_usize_add(v_i_791_, v___x_797_);
v_i_791_ = v___x_798_;
v_b_793_ = v___x_796_;
goto _start;
}
else
{
return v_b_793_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_800_, lean_object* v_i_801_, lean_object* v_stop_802_, lean_object* v_b_803_){
_start:
{
size_t v_i_boxed_804_; size_t v_stop_boxed_805_; lean_object* v_res_806_; 
v_i_boxed_804_ = lean_unbox_usize(v_i_801_);
lean_dec(v_i_801_);
v_stop_boxed_805_ = lean_unbox_usize(v_stop_802_);
lean_dec(v_stop_802_);
v_res_806_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(v_as_800_, v_i_boxed_804_, v_stop_boxed_805_, v_b_803_);
lean_dec_ref(v_as_800_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_807_, size_t v_i_808_, size_t v_stop_809_, lean_object* v_b_810_){
_start:
{
lean_object* v___y_812_; uint8_t v___x_816_; 
v___x_816_ = lean_usize_dec_eq(v_i_808_, v_stop_809_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
v___x_817_ = lean_array_uget_borrowed(v_as_807_, v_i_808_);
v___x_818_ = lean_unsigned_to_nat(0u);
v___x_819_ = lean_array_get_size(v___x_817_);
v___x_820_ = lean_nat_dec_lt(v___x_818_, v___x_819_);
if (v___x_820_ == 0)
{
v___y_812_ = v_b_810_;
goto v___jp_811_;
}
else
{
size_t v___x_821_; size_t v___x_822_; lean_object* v___x_823_; 
v___x_821_ = ((size_t)0ULL);
v___x_822_ = lean_usize_of_nat(v___x_819_);
v___x_823_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__0(v___x_817_, v___x_821_, v___x_822_, v_b_810_);
v___y_812_ = v___x_823_;
goto v___jp_811_;
}
}
else
{
return v_b_810_;
}
v___jp_811_:
{
size_t v___x_813_; size_t v___x_814_; 
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_add(v_i_808_, v___x_813_);
v_i_808_ = v___x_814_;
v_b_810_ = v___y_812_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_824_, lean_object* v_i_825_, lean_object* v_stop_826_, lean_object* v_b_827_){
_start:
{
size_t v_i_boxed_828_; size_t v_stop_boxed_829_; lean_object* v_res_830_; 
v_i_boxed_828_ = lean_unbox_usize(v_i_825_);
lean_dec(v_i_825_);
v_stop_boxed_829_ = lean_unbox_usize(v_stop_826_);
lean_dec(v_stop_826_);
v_res_830_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(v_as_824_, v_i_boxed_828_, v_stop_boxed_829_, v_b_827_);
lean_dec_ref(v_as_824_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0(lean_object* v_initState_831_, lean_object* v_as_832_){
_start:
{
lean_object* v___x_833_; lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_833_ = lean_unsigned_to_nat(0u);
v___x_834_ = lean_array_get_size(v_as_832_);
v___x_835_ = lean_nat_dec_lt(v___x_833_, v___x_834_);
if (v___x_835_ == 0)
{
return v_initState_831_;
}
else
{
size_t v___x_836_; size_t v___x_837_; lean_object* v___x_838_; 
v___x_836_ = ((size_t)0ULL);
v___x_837_ = lean_usize_of_nat(v___x_834_);
v___x_838_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0_spec__1(v_as_832_, v___x_836_, v___x_837_, v_initState_831_);
return v___x_838_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_839_, lean_object* v_as_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2__spec__0(v_initState_839_, v_as_840_);
lean_dec_ref(v_as_840_);
return v_res_841_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_860_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2____boxed(lean_object* v_a_863_){
_start:
{
lean_object* v_res_864_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2_();
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
return v_res_864_;
}
}
static lean_object* _init_l_Lean_Elab_isDeprecatedSyntax___closed__0(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_865_ = lean_box(1);
v___x_866_ = lean_thunk_pure(v___x_865_);
return v___x_866_;
}
}
static lean_object* _init_l_Lean_Elab_isDeprecatedSyntax___closed__1(void){
_start:
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_867_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__0, &l_Lean_Elab_isDeprecatedSyntax___closed__0_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__0);
v___x_868_ = lean_box(0);
v___x_869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_869_, 0, v___x_868_);
lean_ctor_set(v___x_869_, 1, v___x_867_);
return v___x_869_;
}
}
static lean_object* _init_l_Lean_Elab_isDeprecatedSyntax___closed__2(void){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_870_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__1, &l_Lean_Elab_isDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__1);
v___x_871_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_870_);
return v___x_871_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_isDeprecatedSyntax(lean_object* v_env_872_, lean_object* v_kind_873_){
_start:
{
lean_object* v___x_874_; lean_object* v_toEnvExtension_875_; lean_object* v_asyncMode_876_; lean_object* v___x_877_; uint8_t v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v_state_881_; lean_object* v_snd_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_874_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_875_ = lean_ctor_get(v___x_874_, 0);
v_asyncMode_876_ = lean_ctor_get(v_toEnvExtension_875_, 2);
v___x_877_ = lean_box(0);
v___x_878_ = 0;
v___x_879_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_880_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_879_, v_toEnvExtension_875_, v_env_872_, v_asyncMode_876_, v___x_877_, v___x_878_);
v_state_881_ = lean_ctor_get(v___x_880_, 1);
lean_inc(v_state_881_);
lean_dec(v___x_880_);
v_snd_882_ = lean_ctor_get(v_state_881_, 1);
lean_inc(v_snd_882_);
lean_dec(v_state_881_);
v___x_883_ = lean_thunk_get_own(v_snd_882_);
lean_dec(v_snd_882_);
v___x_884_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_kind_873_, v___x_883_);
lean_dec(v___x_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isDeprecatedSyntax___boxed(lean_object* v_env_885_, lean_object* v_kind_886_){
_start:
{
uint8_t v_res_887_; lean_object* v_r_888_; 
v_res_887_ = l_Lean_Elab_isDeprecatedSyntax(v_env_885_, v_kind_886_);
lean_dec(v_kind_886_);
lean_dec_ref(v_env_885_);
v_r_888_ = lean_box(v_res_887_);
return v_r_888_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_889_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
return v___x_891_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_892_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_893_ = lean_unsigned_to_nat(0u);
v___x_894_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_894_, 0, v___x_893_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
lean_ctor_set(v___x_894_, 2, v___x_893_);
lean_ctor_set(v___x_894_, 3, v___x_893_);
lean_ctor_set(v___x_894_, 4, v___x_892_);
lean_ctor_set(v___x_894_, 5, v___x_892_);
lean_ctor_set(v___x_894_, 6, v___x_892_);
lean_ctor_set(v___x_894_, 7, v___x_892_);
lean_ctor_set(v___x_894_, 8, v___x_892_);
lean_ctor_set(v___x_894_, 9, v___x_892_);
lean_ctor_set(v___x_894_, 10, v___x_892_);
return v___x_894_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_895_ = lean_unsigned_to_nat(32u);
v___x_896_ = lean_mk_empty_array_with_capacity(v___x_895_);
v___x_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
return v___x_897_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4(void){
_start:
{
size_t v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_898_ = ((size_t)5ULL);
v___x_899_ = lean_unsigned_to_nat(0u);
v___x_900_ = lean_unsigned_to_nat(32u);
v___x_901_ = lean_mk_empty_array_with_capacity(v___x_900_);
v___x_902_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3);
v___x_903_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_903_, 0, v___x_902_);
lean_ctor_set(v___x_903_, 1, v___x_901_);
lean_ctor_set(v___x_903_, 2, v___x_899_);
lean_ctor_set(v___x_903_, 3, v___x_899_);
lean_ctor_set_usize(v___x_903_, 4, v___x_898_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_904_ = lean_box(1);
v___x_905_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_906_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_907_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set(v___x_907_, 1, v___x_905_);
lean_ctor_set(v___x_907_, 2, v___x_904_);
return v___x_907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
lean_object* v___x_912_; lean_object* v_toCold_913_; lean_object* v_env_914_; lean_object* v_options_915_; uint8_t v___x_916_; lean_object* v_env_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; uint8_t v_tag_922_; 
v___x_912_ = lean_st_ref_get(v___y_910_);
v_toCold_913_ = lean_ctor_get(v___y_909_, 0);
v_env_914_ = lean_ctor_get(v___x_912_, 0);
lean_inc_ref(v_env_914_);
lean_dec(v___x_912_);
v_options_915_ = lean_ctor_get(v_toCold_913_, 2);
v___x_916_ = 0;
v_env_917_ = l_Lean_Environment_setRecordingDeps(v_env_914_, v___x_916_);
v___x_918_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2);
v___x_919_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5);
lean_inc_ref(v_options_915_);
v___x_920_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_920_, 0, v_env_917_);
lean_ctor_set(v___x_920_, 1, v___x_918_);
lean_ctor_set(v___x_920_, 2, v___x_919_);
lean_ctor_set(v___x_920_, 3, v_options_915_);
v___x_921_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
lean_ctor_set(v___x_921_, 1, v_msgData_908_);
v_tag_922_ = 0;
struct lean_results_1 _res = {v___x_921_, v_tag_922_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
lean_object* v_res_927_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msgData_923_, v___y_924_, v___y_925_);
v_res_927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_927_, 0, _res.v0);
}
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
return v_res_927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
lean_object* v_ref_932_; lean_object* v___y_933_; uint8_t v___y_934_; lean_object* v___x_935_; uint8_t v_tag_936_; 
v_ref_932_ = lean_ctor_get(v___y_929_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_928_, v___y_929_, v___y_930_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
lean_inc(v_ref_932_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v_ref_932_);
lean_ctor_set(v___x_935_, 1, v___y_933_);
v_tag_936_ = 1;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_){
_start:
{
lean_object* v_res_941_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_937_, v___y_938_, v___y_939_);
v_res_941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_941_, 0, _res.v0);
}
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
return v_res_941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(lean_object* v_x_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
if (lean_ptr_tag(v_x_942_) == 0)
{
lean_object* v_a_946_; lean_object* v___x_947_; 
v_a_946_ = lean_ctor_get(v_x_942_, 0);
lean_inc(v_a_946_);
lean_dec_ref_known(v_x_942_, 1);
v___x_947_ = l_Lean_stringToMessageData(v_a_946_);
return l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v___x_947_, v___y_943_, v___y_944_);
}
else
{
lean_object* v_a_950_; uint8_t v_tag_951_; 
v_a_950_ = lean_ctor_get(v_x_942_, 0);
lean_inc(v_a_950_);
lean_dec_ref_known(v_x_942_, 1);
v_tag_951_ = 0;
struct lean_results_1 _res = {v_a_950_, v_tag_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg___boxed(lean_object* v_x_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v_res_956_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v_x_952_, v___y_953_, v___y_954_);
v_res_956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_956_, 0, _res.v0);
}
lean_dec(v___y_954_);
lean_dec_ref(v___y_953_);
return v_res_956_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(lean_object* v_opts_957_, lean_object* v_opt_958_){
_start:
{
lean_object* v_name_959_; lean_object* v_defValue_960_; lean_object* v_map_961_; lean_object* v___x_962_; 
v_name_959_ = lean_ctor_get(v_opt_958_, 0);
v_defValue_960_ = lean_ctor_get(v_opt_958_, 1);
v_map_961_ = lean_ctor_get(v_opts_957_, 0);
v___x_962_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_961_, v_name_959_);
if (!lean_is_scalar(v___x_962_))
{
lean_object* v_val_964_; 
v_val_964_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_val_964_);
lean_dec_ref_known(v___x_962_, 1);
if (lean_obj_tag(v_val_964_) == 1)
{
uint8_t v_v_965_; 
v_v_965_ = lean_ctor_get_uint8(v_val_964_, 0);
lean_dec_ref_known(v_val_964_, 0);
return v_v_965_;
}
else
{
uint8_t v___x_966_; 
lean_dec(v_val_964_);
v___x_966_ = lean_unbox(v_defValue_960_);
return v___x_966_;
}
}
else
{
uint8_t v___x_963_; 
v___x_963_ = lean_unbox(v_defValue_960_);
return v___x_963_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_967_, lean_object* v_opt_968_){
_start:
{
uint8_t v_res_969_; lean_object* v_r_970_; 
v_res_969_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v_opts_967_, v_opt_968_);
lean_dec_ref(v_opt_968_);
lean_dec_ref(v_opts_967_);
v_r_970_ = lean_box(v_res_969_);
return v_r_970_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_971_ = lean_box(0);
v___x_972_ = l_Lean_Elab_abortCommandExceptionId;
v___x_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
lean_ctor_set(v___x_973_, 1, v___x_971_);
return v___x_973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_975_; uint8_t v_tag_976_; 
v___x_975_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0);
v_tag_976_ = 1;
struct lean_results_1 _res = {v___x_975_, v_tag_976_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v___y_977_){
_start:
{
lean_object* v_res_978_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
v_res_978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_978_, 0, _res.v0);
}
return v_res_978_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_980_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0));
v___x_981_ = l_Lean_stringToMessageData(v___x_980_);
return v___x_981_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2));
v___x_984_ = l_Lean_stringToMessageData(v___x_983_);
return v___x_984_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(lean_object* v_constName_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_989_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_986_);
v___x_990_ = l_Lean_meta_restrict;
v___x_991_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v___x_989_, v___x_990_);
lean_dec_ref(v___x_989_);
if (v___x_991_ == 0)
{
lean_dec(v_constName_985_);
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
}
else
{
lean_object* v___x_994_; uint8_t v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___y_1000_; uint8_t v___y_1001_; uint8_t v_tag_1002_; 
v___x_994_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1);
v___x_995_ = 0;
v___x_996_ = l_Lean_MessageData_ofConstName(v_constName_985_, v___x_995_);
v___x_997_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_994_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3);
v___x_999_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_999_, 0, v___x_997_);
lean_ctor_set(v___x_999_, 1, v___x_998_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v___x_999_, v___y_986_, v___y_987_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1002_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v_res_1007_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1003_, v___y_1004_, v___y_1005_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(lean_object* v_typeName_1008_, lean_object* v_constName_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v___x_1013_; lean_object* v_env_1014_; uint8_t v___x_1015_; 
v___x_1013_ = lean_st_ref_get(v___y_1011_);
v_env_1014_ = lean_ctor_get(v___x_1013_, 0);
lean_inc_ref(v_env_1014_);
lean_dec(v___x_1013_);
v___x_1015_ = lean_has_compile_error(v_env_1014_, v_constName_1009_);
lean_dec_ref(v_env_1014_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v_env_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1016_ = lean_st_ref_get(v___y_1011_);
v_env_1017_ = lean_ctor_get(v___x_1016_, 0);
lean_inc_ref(v_env_1017_);
lean_dec(v___x_1016_);
v___x_1018_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1010_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_env_1017_, v___x_1018_, v_typeName_1008_, v_constName_1009_);
v___x_1019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1019_, 0, _res.v0);
}
lean_dec_ref(v___x_1018_);
lean_dec_ref(v_env_1017_);
return l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v___x_1019_, v___y_1010_, v___y_1011_);
}
else
{
lean_object* v___y_1022_; uint8_t v___y_1023_; 
lean_inc(v_constName_1009_);
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1009_, v___y_1010_, v___y_1011_);
v___y_1022_ = _res.v0;
v___y_1023_ = _res.v1;
}
if (v___y_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v_env_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_dec(v___y_1022_);
v___x_1024_ = lean_st_ref_get(v___y_1011_);
v_env_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc_ref(v_env_1025_);
lean_dec(v___x_1024_);
v___x_1026_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1010_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_env_1025_, v___x_1026_, v_typeName_1008_, v_constName_1009_);
v___x_1027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1027_, 0, _res.v0);
}
lean_dec_ref(v___x_1026_);
lean_dec_ref(v_env_1025_);
return l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v___x_1027_, v___y_1010_, v___y_1011_);
}
else
{
uint8_t v_tag_1030_; 
lean_dec(v_constName_1009_);
lean_dec(v_typeName_1008_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_1022_, v_tag_1030_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg___boxed(lean_object* v_typeName_1031_, lean_object* v_constName_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
lean_object* v_res_1036_; 
{
struct lean_results_1 _res = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v_typeName_1031_, v_constName_1032_, v___y_1033_, v___y_1034_);
v_res_1036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1036_, 0, _res.v0);
}
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
return v_res_1036_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(lean_object* v_declName_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1));
return l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v___x_1045_, v_declName_1041_, v_a_1042_, v_a_1043_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___boxed(lean_object* v_declName_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(v_declName_1048_, v_a_1049_, v_a_1050_);
v_res_1052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1052_, 0, _res.v0);
}
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(lean_object* v_00_u03b1_1053_, lean_object* v_typeName_1054_, lean_object* v_constName_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
return l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v_typeName_1054_, v_constName_1055_, v___y_1056_, v___y_1057_);
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___boxed(lean_object* v_00_u03b1_1061_, lean_object* v_typeName_1062_, lean_object* v_constName_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v_res_1067_; 
{
struct lean_results_1 _res = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(v_00_u03b1_1061_, v_typeName_1062_, v_constName_1063_, v___y_1064_, v___y_1065_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
return v_res_1067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(lean_object* v_00_u03b1_1068_, lean_object* v_x_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
return l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v_x_1069_, v___y_1070_, v___y_1071_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1075_, lean_object* v_x_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(v_00_u03b1_1075_, v_x_1076_, v___y_1077_, v___y_1078_);
v_res_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1080_, 0, _res.v0);
}
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
return v_res_1080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v_res_1091_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(v_00_u03b1_1087_, v___y_1088_, v___y_1089_);
v_res_1091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1091_, 0, _res.v0);
}
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(lean_object* v_00_u03b1_1092_, lean_object* v_constName_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
return l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1093_, v___y_1094_, v___y_1095_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1099_, lean_object* v_constName_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v_res_1104_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(v_00_u03b1_1099_, v_constName_1100_, v___y_1101_, v___y_1102_);
v_res_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1104_, 0, _res.v0);
}
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
return v_res_1104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1105_, lean_object* v_msg_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
return l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_1106_, v___y_1107_, v___y_1108_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1112_, lean_object* v_msg_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(v_00_u03b1_1112_, v_msg_1113_, v___y_1114_, v___y_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
return v_res_1117_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(uint8_t v___x_1118_, uint8_t v___x_1119_, lean_object* v_s_1120_){
_start:
{
uint8_t v___x_1123_; 
v___x_1123_ = l_Lean_Syntax_isAtom(v_s_1120_);
if (v___x_1123_ == 0)
{
uint8_t v___x_1124_; 
v___x_1124_ = l_Lean_Syntax_isIdent(v_s_1120_);
if (v___x_1124_ == 0)
{
return v___x_1124_;
}
else
{
goto v___jp_1121_;
}
}
else
{
goto v___jp_1121_;
}
v___jp_1121_:
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Lean_Syntax_getHeadInfo(v_s_1120_);
if (lean_obj_tag(v___x_1122_) == 0)
{
lean_dec_ref_known(v___x_1122_, 4);
return v___x_1118_;
}
else
{
lean_dec(v___x_1122_);
return v___x_1119_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed(lean_object* v___x_1125_, lean_object* v___x_1126_, lean_object* v_s_1127_){
_start:
{
uint8_t v___x_8648__boxed_1128_; uint8_t v___x_8649__boxed_1129_; uint8_t v_res_1130_; lean_object* v_r_1131_; 
v___x_8648__boxed_1128_ = lean_unbox(v___x_1125_);
v___x_8649__boxed_1129_ = lean_unbox(v___x_1126_);
v_res_1130_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(v___x_8648__boxed_1128_, v___x_8649__boxed_1129_, v_s_1127_);
lean_dec(v_s_1127_);
v_r_1131_ = lean_box(v_res_1130_);
return v_r_1131_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1132_ = lean_box(0);
v___x_1133_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1133_);
lean_ctor_set(v___x_1134_, 1, v___x_1132_);
return v___x_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg(){
_start:
{
lean_object* v___x_1136_; uint8_t v_tag_1137_; 
v___x_1136_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0);
v_tag_1137_ = 1;
struct lean_results_1 _res = {v___x_1136_, v_tag_1137_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___boxed(lean_object* v___y_1138_){
_start:
{
lean_object* v_res_1139_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
return v_res_1139_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(lean_object* v_env_1140_, lean_object* v_nm_1141_){
_start:
{
uint8_t v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = 1;
v___x_1143_ = l_Lean_Environment_contains(v_env_1140_, v_nm_1141_, v___x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0___boxed(lean_object* v_env_1144_, lean_object* v_nm_1145_){
_start:
{
uint8_t v_res_1146_; lean_object* v_r_1147_; 
v_res_1146_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1144_, v_nm_1145_);
lean_dec(v_nm_1145_);
lean_dec_ref(v_env_1144_);
v_r_1147_ = lean_box(v_res_1146_);
return v_r_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(lean_object* v_env_1148_, lean_object* v_declName_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
uint8_t v___x_1152_; lean_object* v_env_1153_; uint8_t v___x_1154_; 
v___x_1152_ = 0;
v_env_1153_ = l_Lean_Environment_setExporting(v_env_1148_, v___x_1152_);
v___x_1154_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1153_, v_declName_1149_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; uint8_t v___x_1156_; 
lean_inc(v_declName_1149_);
v___x_1155_ = l_Lean_mkPrivateName(v_env_1153_, v_declName_1149_);
v___x_1156_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1153_, v___x_1155_);
lean_dec(v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_privateToUserName_x3f(v_declName_1149_);
if (!lean_is_scalar(v___x_1157_))
{
lean_object* v_val_1160_; uint8_t v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v_val_1160_ = lean_ctor_get(v___x_1157_, 0);
lean_inc(v_val_1160_);
lean_dec_ref_known(v___x_1157_, 1);
v___x_1161_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1153_, v_val_1160_);
lean_dec(v_val_1160_);
lean_dec_ref(v_env_1153_);
v___x_1162_ = lean_box(v___x_1161_);
v___x_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1162_);
lean_ctor_set(v___x_1163_, 1, v___y_1151_);
return v___x_1163_;
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_dec_ref(v_env_1153_);
v___x_1158_ = lean_box(v___x_1156_);
v___x_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___y_1151_);
return v___x_1159_;
}
}
else
{
lean_object* v___x_1164_; lean_object* v___x_1165_; 
lean_dec_ref(v_env_1153_);
lean_dec(v_declName_1149_);
v___x_1164_ = lean_box(v___x_1156_);
v___x_1165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1164_);
lean_ctor_set(v___x_1165_, 1, v___y_1151_);
return v___x_1165_;
}
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
lean_dec_ref(v_env_1153_);
lean_dec(v_declName_1149_);
v___x_1166_ = lean_box(v___x_1154_);
v___x_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v___y_1151_);
return v___x_1167_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed(lean_object* v_env_1168_, lean_object* v_declName_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(v_env_1168_, v_declName_1169_, v___y_1170_, v___y_1171_);
lean_dec_ref(v___y_1170_);
return v_res_1172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(lean_object* v_ref_1173_, lean_object* v_msg_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v_toCold_1178_; lean_object* v_currRecDepth_1179_; lean_object* v_ref_1180_; uint16_t v_optionFlags_1181_; uint8_t v_suppressElabErrors_1182_; uint8_t v_checkDeprecated_1183_; uint8_t v_isRecordingDeps_1184_; lean_object* v_ref_1185_; lean_object* v___x_1186_; lean_object* v___y_1187_; uint8_t v___y_1188_; 
v_toCold_1178_ = lean_ctor_get(v___y_1175_, 0);
v_currRecDepth_1179_ = lean_ctor_get(v___y_1175_, 1);
v_ref_1180_ = lean_ctor_get(v___y_1175_, 2);
v_optionFlags_1181_ = lean_ctor_get_uint16(v___y_1175_, sizeof(void*)*3);
v_suppressElabErrors_1182_ = lean_ctor_get_uint8(v___y_1175_, sizeof(void*)*3 + 2);
v_checkDeprecated_1183_ = lean_ctor_get_uint8(v___y_1175_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1184_ = lean_ctor_get_uint8(v___y_1175_, sizeof(void*)*3 + 4);
v_ref_1185_ = l_Lean_replaceRef(v_ref_1173_, v_ref_1180_);
lean_inc(v_currRecDepth_1179_);
lean_inc_ref(v_toCold_1178_);
v___x_1186_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1186_, 0, v_toCold_1178_);
lean_ctor_set(v___x_1186_, 1, v_currRecDepth_1179_);
lean_ctor_set(v___x_1186_, 2, v_ref_1185_);
lean_ctor_set_uint16(v___x_1186_, sizeof(void*)*3, v_optionFlags_1181_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3 + 2, v_suppressElabErrors_1182_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3 + 3, v_checkDeprecated_1183_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*3 + 4, v_isRecordingDeps_1184_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_1174_, v___x_1186_, v___y_1176_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
lean_dec_ref_known(v___x_1186_, 3);
struct lean_results_1 _res = {v___y_1187_, v___y_1188_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg___boxed(lean_object* v_ref_1189_, lean_object* v_msg_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_ref_1189_, v_msg_1190_, v___y_1191_, v___y_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v_ref_1189_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(lean_object* v_env_1195_, lean_object* v_currNamespace_1196_, lean_object* v_openDecls_1197_, lean_object* v_n_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1201_ = l_Lean_ResolveName_resolveNamespace(v_env_1195_, v_currNamespace_1196_, v_openDecls_1197_, v_n_1198_);
v___x_1202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
lean_ctor_set(v___x_1202_, 1, v___y_1200_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed(lean_object* v_env_1203_, lean_object* v_currNamespace_1204_, lean_object* v_openDecls_1205_, lean_object* v_n_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(v_env_1203_, v_currNamespace_1204_, v_openDecls_1205_, v_n_1206_, v___y_1207_, v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec_ref(v_env_1203_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(lean_object* v_env_1210_, lean_object* v___x_1211_, lean_object* v_currNamespace_1212_, lean_object* v_openDecls_1213_, lean_object* v_n_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = l_Lean_ResolveName_resolveGlobalName(v_env_1210_, v___x_1211_, v_currNamespace_1212_, v_openDecls_1213_, v_n_1214_);
v___x_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
lean_ctor_set(v___x_1218_, 1, v___y_1216_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed(lean_object* v_env_1219_, lean_object* v___x_1220_, lean_object* v_currNamespace_1221_, lean_object* v_openDecls_1222_, lean_object* v_n_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
v_res_1226_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(v_env_1219_, v___x_1220_, v_currNamespace_1221_, v_openDecls_1222_, v_n_1223_, v___y_1224_, v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec_ref(v___x_1220_);
lean_dec_ref(v_env_1219_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(lean_object* v_currNamespace_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v___x_1230_; 
v___x_1230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1230_, 0, v_currNamespace_1227_);
lean_ctor_set(v___x_1230_, 1, v___y_1229_);
return v___x_1230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed(lean_object* v_currNamespace_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(v_currNamespace_1231_, v___y_1232_, v___y_1233_);
lean_dec_ref(v___y_1232_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(lean_object* v_x_1235_, lean_object* v___y_1236_){
_start:
{
if (lean_ptr_tag(v_x_1235_) == 0)
{
lean_object* v_a_1237_; lean_object* v___x_1238_; 
v_a_1237_ = lean_ctor_get(v_x_1235_, 0);
lean_inc(v_a_1237_);
v___x_1238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_a_1237_);
lean_ctor_set(v___x_1238_, 1, v___y_1236_);
return v___x_1238_;
}
else
{
lean_object* v_a_1239_; lean_object* v___x_1240_; 
v_a_1239_ = lean_ctor_get(v_x_1235_, 0);
lean_inc(v_a_1239_);
v___x_1240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1240_, 0, v_a_1239_);
lean_ctor_set(v___x_1240_, 1, v___y_1236_);
return v___x_1240_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg___boxed(lean_object* v_x_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v_x_1241_, v___y_1242_);
lean_dec_ref(v_x_1241_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(lean_object* v_env_1244_, lean_object* v_stx_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_1244_, v_stx_1245_, v___y_1246_, v___y_1247_);
if (lean_ptr_tag(v___x_1248_) == 0)
{
lean_object* v_a_1249_; 
v_a_1249_ = lean_ctor_get(v___x_1248_, 0);
lean_inc(v_a_1249_);
if (!lean_is_scalar(v_a_1249_))
{
lean_object* v_val_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1288_; 
v_val_1260_ = lean_ctor_get(v_a_1249_, 0);
v_isSharedCheck_1288_ = !lean_is_exclusive(v_a_1249_);
if (v_isSharedCheck_1288_ == 0)
{
v___x_1262_ = v_a_1249_;
v_isShared_1263_ = v_isSharedCheck_1288_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_val_1260_);
lean_dec(v_a_1249_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1288_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v_snd_1264_; 
v_snd_1264_ = lean_ctor_get(v_val_1260_, 1);
lean_inc(v_snd_1264_);
lean_dec(v_val_1260_);
if (lean_obj_tag(v_snd_1264_) == 0)
{
lean_object* v_a_1265_; lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1274_; 
lean_del_object(v___x_1262_);
v_a_1265_ = lean_ctor_get(v___x_1248_, 1);
lean_inc(v_a_1265_);
lean_dec_ref_known(v___x_1248_, 2);
v_a_1266_ = lean_ctor_get(v_snd_1264_, 0);
v_isSharedCheck_1274_ = !lean_is_exclusive(v_snd_1264_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1268_ = v_snd_1264_;
v_isShared_1269_ = v_isSharedCheck_1274_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_dec(v_snd_1264_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1274_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1271_; 
if (v_isShared_1269_ == 0)
{
v___x_1271_ = v___x_1268_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1266_);
v___x_1271_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; 
v___x_1272_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v___x_1271_, v_a_1265_);
lean_dec_ref(v___x_1271_);
return v___x_1272_;
}
}
}
else
{
lean_object* v_a_1275_; lean_object* v_a_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1287_; 
v_a_1275_ = lean_ctor_get(v___x_1248_, 1);
lean_inc(v_a_1275_);
lean_dec_ref_known(v___x_1248_, 2);
v_a_1276_ = lean_ctor_get(v_snd_1264_, 0);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_snd_1264_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1278_ = v_snd_1264_;
v_isShared_1279_ = v_isSharedCheck_1287_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_a_1276_);
lean_dec(v_snd_1264_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1287_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1281_; 
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v_a_1276_);
v___x_1281_ = v___x_1262_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_a_1276_);
v___x_1281_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
lean_object* v___x_1283_; 
if (v_isShared_1279_ == 0)
{
lean_ctor_set(v___x_1278_, 0, v___x_1281_);
v___x_1283_ = v___x_1278_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1281_);
v___x_1283_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1284_; 
v___x_1284_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v___x_1283_, v_a_1275_);
lean_dec_ref(v___x_1283_);
return v___x_1284_;
}
}
}
}
}
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1258_; 
v_a_1250_ = lean_ctor_get(v___x_1248_, 1);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1258_ == 0)
{
lean_object* v_unused_1259_; 
v_unused_1259_ = lean_ctor_get(v___x_1248_, 0);
lean_dec(v_unused_1259_);
v___x_1252_ = v___x_1248_;
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1248_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1254_; lean_object* v___x_1256_; 
v___x_1254_ = lean_box(0);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v___x_1254_);
v___x_1256_ = v___x_1252_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_a_1250_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
}
else
{
lean_object* v_a_1289_; lean_object* v_a_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1297_; 
v_a_1289_ = lean_ctor_get(v___x_1248_, 0);
v_a_1290_ = lean_ctor_get(v___x_1248_, 1);
v_isSharedCheck_1297_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1292_ = v___x_1248_;
v_isShared_1293_ = v_isSharedCheck_1297_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_a_1290_);
lean_inc(v_a_1289_);
lean_dec(v___x_1248_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1297_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v___x_1295_; 
if (v_isShared_1293_ == 0)
{
v___x_1295_ = v___x_1292_;
goto v_reusejp_1294_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v_a_1289_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v_a_1290_);
v___x_1295_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1294_;
}
v_reusejp_1294_:
{
return v___x_1295_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed(lean_object* v_env_1298_, lean_object* v_stx_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(v_env_1298_, v_stx_1299_, v___y_1300_, v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec_ref(v_env_1298_);
return v_res_1302_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = l_Lean_maxRecDepthErrorMessage;
v___x_1309_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
return v___x_1309_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1310_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3);
v___x_1311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1310_);
return v___x_1311_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1312_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4);
v___x_1313_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2));
v___x_1314_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
lean_ctor_set(v___x_1314_, 1, v___x_1312_);
return v___x_1314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(lean_object* v_ref_1315_){
_start:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v_tag_1319_; 
v___x_1317_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5);
v___x_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1318_, 0, v_ref_1315_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v___x_1318_, v_tag_1319_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___boxed(lean_object* v_ref_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v_res_1322_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_ref_1320_);
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(lean_object* v_cls_1326_, lean_object* v_msg_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v_ref_1331_; lean_object* v___y_1332_; uint8_t v___y_1333_; lean_object* v___x_1334_; lean_object* v_traceState_1335_; lean_object* v_env_1336_; lean_object* v_nextMacroScope_1337_; lean_object* v_ngen_1338_; lean_object* v_auxDeclNGen_1339_; lean_object* v_cache_1340_; lean_object* v_recordedDeps_1341_; lean_object* v_messages_1342_; lean_object* v_infoState_1343_; lean_object* v_snapshotTasks_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1372_; 
v_ref_1331_ = lean_ctor_get(v___y_1328_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_1327_, v___y_1328_, v___y_1329_);
v___y_1332_ = _res.v0;
v___y_1333_ = _res.v1;
}
v___x_1334_ = lean_st_ref_take(v___y_1329_);
v_traceState_1335_ = lean_ctor_get(v___x_1334_, 4);
v_env_1336_ = lean_ctor_get(v___x_1334_, 0);
v_nextMacroScope_1337_ = lean_ctor_get(v___x_1334_, 1);
v_ngen_1338_ = lean_ctor_get(v___x_1334_, 2);
v_auxDeclNGen_1339_ = lean_ctor_get(v___x_1334_, 3);
v_cache_1340_ = lean_ctor_get(v___x_1334_, 5);
v_recordedDeps_1341_ = lean_ctor_get(v___x_1334_, 6);
v_messages_1342_ = lean_ctor_get(v___x_1334_, 7);
v_infoState_1343_ = lean_ctor_get(v___x_1334_, 8);
v_snapshotTasks_1344_ = lean_ctor_get(v___x_1334_, 9);
v_isSharedCheck_1372_ = !lean_is_exclusive(v___x_1334_);
if (v_isSharedCheck_1372_ == 0)
{
v___x_1346_ = v___x_1334_;
v_isShared_1347_ = v_isSharedCheck_1372_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_snapshotTasks_1344_);
lean_inc(v_infoState_1343_);
lean_inc(v_messages_1342_);
lean_inc(v_recordedDeps_1341_);
lean_inc(v_cache_1340_);
lean_inc(v_traceState_1335_);
lean_inc(v_auxDeclNGen_1339_);
lean_inc(v_ngen_1338_);
lean_inc(v_nextMacroScope_1337_);
lean_inc(v_env_1336_);
lean_dec(v___x_1334_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1372_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
uint64_t v_tid_1348_; lean_object* v_traces_1349_; lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1371_; 
v_tid_1348_ = lean_ctor_get_uint64(v_traceState_1335_, sizeof(void*)*1);
v_traces_1349_ = lean_ctor_get(v_traceState_1335_, 0);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_traceState_1335_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1351_ = v_traceState_1335_;
v_isShared_1352_ = v_isSharedCheck_1371_;
goto v_resetjp_1350_;
}
else
{
lean_inc(v_traces_1349_);
lean_dec(v_traceState_1335_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1371_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; double v___x_1355_; uint8_t v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1364_; 
v___x_1353_ = lean_box(0);
v___x_1354_ = lean_box(0);
v___x_1355_ = lean_float_of_bits(0ULL);
v___x_1356_ = 0;
v___x_1357_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0));
v___x_1358_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1358_, 0, v_cls_1326_);
lean_ctor_set(v___x_1358_, 1, v___x_1354_);
lean_ctor_set(v___x_1358_, 2, v___x_1357_);
lean_ctor_set_float(v___x_1358_, sizeof(void*)*3, v___x_1355_);
lean_ctor_set_float(v___x_1358_, sizeof(void*)*3 + 8, v___x_1355_);
lean_ctor_set_uint8(v___x_1358_, sizeof(void*)*3 + 16, v___x_1356_);
v___x_1359_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
v___x_1360_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1358_);
lean_ctor_set(v___x_1360_, 1, v___y_1332_);
lean_ctor_set(v___x_1360_, 2, v___x_1359_);
lean_inc(v_ref_1331_);
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v_ref_1331_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
v___x_1362_ = l_Lean_PersistentArray_push___redArg(v_traces_1349_, v___x_1361_);
if (v_isShared_1352_ == 0)
{
lean_ctor_set(v___x_1351_, 0, v___x_1362_);
v___x_1364_ = v___x_1351_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v___x_1362_);
lean_ctor_set_uint64(v_reuseFailAlloc_1370_, sizeof(void*)*1, v_tid_1348_);
v___x_1364_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1366_; 
if (v_isShared_1347_ == 0)
{
lean_ctor_set(v___x_1346_, 4, v___x_1364_);
v___x_1366_ = v___x_1346_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_env_1336_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_nextMacroScope_1337_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_ngen_1338_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v_auxDeclNGen_1339_);
lean_ctor_set(v_reuseFailAlloc_1369_, 4, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1369_, 5, v_cache_1340_);
lean_ctor_set(v_reuseFailAlloc_1369_, 6, v_recordedDeps_1341_);
lean_ctor_set(v_reuseFailAlloc_1369_, 7, v_messages_1342_);
lean_ctor_set(v_reuseFailAlloc_1369_, 8, v_infoState_1343_);
lean_ctor_set(v_reuseFailAlloc_1369_, 9, v_snapshotTasks_1344_);
v___x_1366_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1367_; uint8_t v_tag_1368_; 
v___x_1367_ = lean_st_ref_put(v___y_1329_, v___x_1366_);
v_tag_1368_ = 0;
struct lean_results_1 _res = {v___x_1353_, v_tag_1368_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___boxed(lean_object* v_cls_1373_, lean_object* v_msg_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_){
_start:
{
lean_object* v_res_1378_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_cls_1373_, v_msg_1374_, v___y_1375_, v___y_1376_);
v_res_1378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1378_, 0, _res.v0);
}
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
return v_res_1378_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(lean_object* v_as_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
if (!lean_is_scalar(v_as_1382_))
{
lean_object* v_toCold_1388_; lean_object* v_options_1389_; uint8_t v_hasTrace_1390_; 
v_toCold_1388_ = lean_ctor_get(v___y_1383_, 0);
v_options_1389_ = lean_ctor_get(v_toCold_1388_, 2);
v_hasTrace_1390_ = lean_ctor_get_uint8(v_options_1389_, sizeof(void*)*1);
if (v_hasTrace_1390_ == 0)
{
lean_object* v_tail_1391_; 
v_tail_1391_ = lean_ctor_get(v_as_1382_, 1);
lean_inc(v_tail_1391_);
lean_dec_ref_known(v_as_1382_, 2);
v_as_1382_ = v_tail_1391_;
goto _start;
}
else
{
lean_object* v_head_1394_; lean_object* v_tail_1395_; lean_object* v_fst_1396_; lean_object* v_snd_1397_; lean_object* v_inheritedTraceOptions_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; uint8_t v___x_1401_; 
v_head_1394_ = lean_ctor_get(v_as_1382_, 0);
lean_inc(v_head_1394_);
v_tail_1395_ = lean_ctor_get(v_as_1382_, 1);
lean_inc(v_tail_1395_);
lean_dec_ref_known(v_as_1382_, 2);
v_fst_1396_ = lean_ctor_get(v_head_1394_, 0);
lean_inc_n(v_fst_1396_, 2);
v_snd_1397_ = lean_ctor_get(v_head_1394_, 1);
lean_inc(v_snd_1397_);
lean_dec(v_head_1394_);
v_inheritedTraceOptions_1398_ = lean_ctor_get(v_toCold_1388_, 11);
v___x_1399_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1));
v___x_1400_ = l_Lean_Name_append(v___x_1399_, v_fst_1396_);
v___x_1401_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1398_, v_options_1389_, v___x_1400_);
lean_dec(v___x_1400_);
if (v___x_1401_ == 0)
{
lean_dec(v_snd_1397_);
lean_dec(v_fst_1396_);
v_as_1382_ = v_tail_1395_;
goto _start;
}
else
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___y_1406_; uint8_t v___y_1407_; 
v___x_1404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1404_, 0, v_snd_1397_);
v___x_1405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_fst_1396_, v___x_1405_, v___y_1383_, v___y_1384_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_dec(v___y_1406_);
v_as_1382_ = v_tail_1395_;
goto _start;
}
else
{
lean_dec(v_tail_1395_);
struct lean_results_1 _res = {v___y_1406_, v___y_1407_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1386_; uint8_t v_tag_1387_; 
v___x_1386_ = lean_box(0);
v_tag_1387_ = 0;
struct lean_results_1 _res = {v___x_1386_, v_tag_1387_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___boxed(lean_object* v_as_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_){
_start:
{
lean_object* v_res_1414_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(v_as_1410_, v___y_1411_, v___y_1412_);
v_res_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1414_, 0, _res.v0);
}
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
return v_res_1414_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(lean_object* v_keys_1415_, lean_object* v_k_1416_, uint8_t v_miss_1417_, size_t v_i_1418_){
_start:
{
size_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = lean_array_size(v_keys_1415_);
v___x_1420_ = lean_usize_dec_lt(v_i_1418_, v___x_1419_);
if (v___x_1420_ == 0)
{
return v_miss_1417_;
}
else
{
lean_object* v_key_1421_; uint8_t v___x_1422_; 
v_key_1421_ = lean_array_uget_borrowed(v_keys_1415_, v_i_1418_);
v___x_1422_ = l_Lean_instBEqExtraModUse_beq(v_k_1416_, v_key_1421_);
if (v___x_1422_ == 0)
{
size_t v___x_1423_; size_t v___x_1424_; 
v___x_1423_ = ((size_t)1ULL);
v___x_1424_ = lean_usize_add(v_i_1418_, v___x_1423_);
v_i_1418_ = v___x_1424_;
goto _start;
}
else
{
return v___x_1422_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg___boxed(lean_object* v_keys_1426_, lean_object* v_k_1427_, lean_object* v_miss_1428_, lean_object* v_i_1429_){
_start:
{
uint8_t v_miss_boxed_1430_; size_t v_i_boxed_1431_; uint8_t v_res_1432_; lean_object* v_r_1433_; 
v_miss_boxed_1430_ = lean_unbox(v_miss_1428_);
v_i_boxed_1431_ = lean_unbox_usize(v_i_1429_);
lean_dec(v_i_1429_);
v_res_1432_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_keys_1426_, v_k_1427_, v_miss_boxed_1430_, v_i_boxed_1431_);
lean_dec_ref(v_k_1427_);
lean_dec_ref(v_keys_1426_);
v_r_1433_ = lean_box(v_res_1432_);
return v_r_1433_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(lean_object* v_x_1434_, size_t v_x_1435_, lean_object* v_x_1436_){
_start:
{
if (lean_ptr_tag(v_x_1434_) == 0)
{
lean_object* v_es_1437_; lean_object* v___x_1438_; size_t v___x_1439_; size_t v___x_1440_; lean_object* v_j_1441_; lean_object* v___x_1442_; 
v_es_1437_ = lean_ctor_get(v_x_1434_, 0);
v___x_1438_ = lean_box(2);
v___x_1439_ = ((size_t)31ULL);
v___x_1440_ = lean_usize_land(v_x_1435_, v___x_1439_);
v_j_1441_ = lean_usize_to_nat(v___x_1440_);
v___x_1442_ = lean_array_get_borrowed(v___x_1438_, v_es_1437_, v_j_1441_);
lean_dec(v_j_1441_);
switch(lean_obj_tag(v___x_1442_))
{
case 0:
{
lean_object* v_key_1443_; uint8_t v___x_1444_; 
v_key_1443_ = lean_ctor_get(v___x_1442_, 0);
v___x_1444_ = l_Lean_instBEqExtraModUse_beq(v_x_1436_, v_key_1443_);
return v___x_1444_;
}
case 1:
{
lean_object* v_node_1445_; size_t v___x_1446_; size_t v___x_1447_; 
v_node_1445_ = lean_ctor_get(v___x_1442_, 0);
v___x_1446_ = ((size_t)5ULL);
v___x_1447_ = lean_usize_shift_right(v_x_1435_, v___x_1446_);
v_x_1434_ = v_node_1445_;
v_x_1435_ = v___x_1447_;
goto _start;
}
case 2:
{
uint8_t v___x_1449_; 
v___x_1449_ = 0;
return v___x_1449_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1450_; uint8_t v___x_1451_; size_t v_i_1452_; uint8_t v___x_1453_; 
v_ks_1450_ = lean_ctor_get(v_x_1434_, 0);
v___x_1451_ = 0;
v_i_1452_ = ((size_t)0ULL);
v___x_1453_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_ks_1450_, v_x_1436_, v___x_1451_, v_i_1452_);
return v___x_1453_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_x_1454_, lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
size_t v_x_9096__boxed_1457_; uint8_t v_res_1458_; lean_object* v_r_1459_; 
v_x_9096__boxed_1457_ = lean_unbox_usize(v_x_1455_);
lean_dec(v_x_1455_);
v_res_1458_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_1454_, v_x_9096__boxed_1457_, v_x_1456_);
lean_dec_ref(v_x_1456_);
lean_dec_ref(v_x_1454_);
v_r_1459_ = lean_box(v_res_1458_);
return v_r_1459_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(lean_object* v_x_1460_, lean_object* v_x_1461_){
_start:
{
uint64_t v___x_1462_; size_t v___x_1463_; uint8_t v___x_1464_; 
v___x_1462_ = l_Lean_instHashableExtraModUse_hash(v_x_1461_);
v___x_1463_ = lean_uint64_to_usize(v___x_1462_);
v___x_1464_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_1460_, v___x_1463_, v_x_1461_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_x_1465_, lean_object* v_x_1466_){
_start:
{
uint8_t v_res_1467_; lean_object* v_r_1468_; 
v_res_1467_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v_x_1465_, v_x_1466_);
lean_dec_ref(v_x_1466_);
lean_dec_ref(v_x_1465_);
v_r_1468_ = lean_box(v_res_1467_);
return v_r_1468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0(lean_object* v_addEntryFn_1469_, lean_object* v_entry_1470_, lean_object* v_s_1471_){
_start:
{
lean_object* v_importedEntries_1472_; lean_object* v_state_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1481_; 
v_importedEntries_1472_ = lean_ctor_get(v_s_1471_, 0);
v_state_1473_ = lean_ctor_get(v_s_1471_, 1);
v_isSharedCheck_1481_ = !lean_is_exclusive(v_s_1471_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1475_ = v_s_1471_;
v_isShared_1476_ = v_isSharedCheck_1481_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_state_1473_);
lean_inc(v_importedEntries_1472_);
lean_dec(v_s_1471_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1481_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v_state_1477_; lean_object* v___x_1479_; 
v_state_1477_ = lean_apply_2(v_addEntryFn_1469_, v_state_1473_, v_entry_1470_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 1, v_state_1477_);
v___x_1479_ = v___x_1475_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v_importedEntries_1472_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_state_1477_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1482_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
return v___x_1483_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1484_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0);
v___x_1485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
return v___x_1485_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_1486_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_1487_; lean_object* v___x_1488_; 
v___x_1487_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2);
v___x_1488_ = lean_thunk_pure(v___x_1487_);
return v___x_1488_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4(void){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1489_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3);
v___x_1490_ = lean_box(0);
v___x_1491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
lean_ctor_set(v___x_1491_, 1, v___x_1489_);
return v___x_1491_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5(void){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1492_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4);
v___x_1493_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1492_);
return v___x_1493_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9(void){
_start:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1498_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8));
v___x_1499_ = l_Lean_stringToMessageData(v___x_1498_);
return v___x_1499_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10));
v___x_1502_ = l_Lean_stringToMessageData(v___x_1501_);
return v___x_1502_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12(void){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1503_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0));
v___x_1504_ = l_Lean_stringToMessageData(v___x_1503_);
return v___x_1504_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13(void){
_start:
{
lean_object* v_cls_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v_cls_1505_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7));
v___x_1506_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1));
v___x_1507_ = l_Lean_Name_append(v___x_1506_, v_cls_1505_);
return v___x_1507_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15(void){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1509_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14));
v___x_1510_ = l_Lean_stringToMessageData(v___x_1509_);
return v___x_1510_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17(void){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1512_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16));
v___x_1513_ = l_Lean_stringToMessageData(v___x_1512_);
return v___x_1513_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(lean_object* v_mod_1518_, uint8_t v_isMeta_1519_, lean_object* v_hint_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___x_1540_; lean_object* v_env_1541_; uint8_t v_isExporting_1542_; lean_object* v_entry_1543_; lean_object* v___x_1544_; lean_object* v_env_1545_; lean_object* v___x_1546_; lean_object* v_toEnvExtension_1547_; lean_object* v_addEntryFn_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v_state_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1630_; 
v___x_1540_ = lean_st_ref_get(v___y_1522_);
v_env_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc_ref(v_env_1541_);
lean_dec(v___x_1540_);
v_isExporting_1542_ = lean_ctor_get_uint8(v_env_1541_, sizeof(void*)*13);
lean_dec_ref(v_env_1541_);
lean_inc(v_mod_1518_);
v_entry_1543_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_1543_, 0, v_mod_1518_);
lean_ctor_set_uint8(v_entry_1543_, sizeof(void*)*1, v_isExporting_1542_);
lean_ctor_set_uint8(v_entry_1543_, sizeof(void*)*1 + 1, v_isMeta_1519_);
v___x_1544_ = lean_st_ref_get(v___y_1522_);
v_env_1545_ = lean_ctor_get(v___x_1544_, 0);
lean_inc_ref(v_env_1545_);
lean_dec(v___x_1544_);
v___x_1546_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_1547_ = lean_ctor_get(v___x_1546_, 0);
v_addEntryFn_1548_ = lean_ctor_get(v___x_1546_, 3);
v___x_1549_ = lean_box(1);
v___x_1550_ = lean_box(0);
v___x_1551_ = 0;
v___x_1552_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5);
v___x_1553_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1552_, v_toEnvExtension_1547_, v_env_1545_, v___x_1549_, v___x_1550_, v___x_1551_);
lean_dec_ref(v_env_1545_);
v_state_1554_ = lean_ctor_get(v___x_1553_, 1);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1553_);
if (v_isSharedCheck_1630_ == 0)
{
lean_object* v_unused_1631_; 
v_unused_1631_ = lean_ctor_get(v___x_1553_, 0);
lean_dec(v_unused_1631_);
v___x_1556_ = v___x_1553_;
v_isShared_1557_ = v_isSharedCheck_1630_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_state_1554_);
lean_dec(v___x_1553_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1630_;
goto v_resetjp_1555_;
}
v___jp_1524_:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v_tag_1539_; 
v___x_1536_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1);
v___x_1537_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1537_, 0, v___y_1535_);
lean_ctor_set(v___x_1537_, 1, v___y_1526_);
lean_ctor_set(v___x_1537_, 2, v___y_1533_);
lean_ctor_set(v___x_1537_, 3, v___y_1534_);
lean_ctor_set(v___x_1537_, 4, v___y_1532_);
lean_ctor_set(v___x_1537_, 5, v___x_1536_);
lean_ctor_set(v___x_1537_, 6, v___y_1530_);
lean_ctor_set(v___x_1537_, 7, v___y_1531_);
lean_ctor_set(v___x_1537_, 8, v___y_1529_);
lean_ctor_set(v___x_1537_, 9, v___y_1525_);
v___x_1538_ = lean_st_ref_put(v___y_1528_, v___x_1537_);
v_tag_1539_ = 0;
struct lean_results_1 _res = {v___y_1527_, v_tag_1539_};
return _res;
}
v_resetjp_1555_:
{
lean_object* v_snd_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1628_; 
v_snd_1558_ = lean_ctor_get(v_state_1554_, 1);
v_isSharedCheck_1628_ = !lean_is_exclusive(v_state_1554_);
if (v_isSharedCheck_1628_ == 0)
{
lean_object* v_unused_1629_; 
v_unused_1629_ = lean_ctor_get(v_state_1554_, 0);
lean_dec(v_unused_1629_);
v___x_1560_ = v_state_1554_;
v_isShared_1561_ = v_isSharedCheck_1628_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_snd_1558_);
lean_dec(v_state_1554_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1628_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1562_ = lean_thunk_get_own(v_snd_1558_);
lean_dec(v_snd_1558_);
v___x_1563_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v___x_1562_, v_entry_1543_);
lean_dec(v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v_toCold_1564_; lean_object* v_options_1565_; lean_object* v_inheritedTraceOptions_1566_; uint8_t v_hasTrace_1567_; lean_object* v___f_1568_; uint8_t v___x_1569_; lean_object* v___y_1571_; 
v_toCold_1564_ = lean_ctor_get(v___y_1521_, 0);
v_options_1565_ = lean_ctor_get(v_toCold_1564_, 2);
v_inheritedTraceOptions_1566_ = lean_ctor_get(v_toCold_1564_, 11);
v_hasTrace_1567_ = lean_ctor_get_uint8(v_options_1565_, sizeof(void*)*1);
lean_inc(v_addEntryFn_1548_);
v___f_1568_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0), 3, 2);
lean_closure_set(v___f_1568_, 0, v_addEntryFn_1548_);
lean_closure_set(v___f_1568_, 1, v_entry_1543_);
v___x_1569_ = 1;
if (v_hasTrace_1567_ == 0)
{
lean_del_object(v___x_1560_);
lean_del_object(v___x_1556_);
lean_dec(v_hint_1520_);
lean_dec(v_mod_1518_);
v___y_1571_ = v___y_1522_;
goto v___jp_1570_;
}
else
{
lean_object* v_cls_1588_; lean_object* v___y_1590_; lean_object* v___y_1591_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___x_1613_; uint8_t v___x_1614_; 
v_cls_1588_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7));
v___x_1613_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13);
v___x_1614_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1566_, v_options_1565_, v___x_1613_);
if (v___x_1614_ == 0)
{
lean_del_object(v___x_1560_);
lean_del_object(v___x_1556_);
lean_dec(v_hint_1520_);
lean_dec(v_mod_1518_);
v___y_1571_ = v___y_1522_;
goto v___jp_1570_;
}
else
{
lean_object* v___x_1615_; lean_object* v___y_1617_; 
v___x_1615_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15);
if (v_isExporting_1542_ == 0)
{
lean_object* v___x_1624_; 
v___x_1624_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__20));
v___y_1617_ = v___x_1624_;
goto v___jp_1616_;
}
else
{
lean_object* v___x_1625_; 
v___x_1625_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__21));
v___y_1617_ = v___x_1625_;
goto v___jp_1616_;
}
v___jp_1616_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
lean_inc_ref(v___y_1617_);
v___x_1618_ = l_Lean_stringToMessageData(v___y_1617_);
v___x_1619_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1615_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
v___x_1620_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17);
v___x_1621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1619_);
lean_ctor_set(v___x_1621_, 1, v___x_1620_);
if (v_isMeta_1519_ == 0)
{
lean_object* v___x_1622_; 
v___x_1622_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18));
v___y_1598_ = v___x_1621_;
v___y_1599_ = v___x_1622_;
goto v___jp_1597_;
}
else
{
lean_object* v___x_1623_; 
v___x_1623_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__19));
v___y_1598_ = v___x_1621_;
v___y_1599_ = v___x_1623_;
goto v___jp_1597_;
}
}
}
v___jp_1589_:
{
lean_object* v___x_1593_; 
if (v_isShared_1561_ == 0)
{
lean_ctor_set_tag(v___x_1560_, 8);
lean_ctor_set(v___x_1560_, 1, v___y_1591_);
lean_ctor_set(v___x_1560_, 0, v___y_1590_);
v___x_1593_ = v___x_1560_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v___y_1590_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v___y_1591_);
v___x_1593_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
lean_object* v___y_1594_; uint8_t v___y_1595_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_cls_1588_, v___x_1593_, v___y_1521_, v___y_1522_);
v___y_1594_ = _res.v0;
v___y_1595_ = _res.v1;
}
if (v___y_1595_ == 0)
{
lean_dec(v___y_1594_);
v___y_1571_ = v___y_1522_;
goto v___jp_1570_;
}
else
{
lean_dec_ref(v___f_1568_);
struct lean_results_1 _res = {v___y_1594_, v___y_1595_};
return _res;
}
}
}
v___jp_1597_:
{
lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_inc_ref(v___y_1599_);
v___x_1600_ = l_Lean_stringToMessageData(v___y_1599_);
if (v_isShared_1557_ == 0)
{
lean_ctor_set_tag(v___x_1556_, 8);
lean_ctor_set(v___x_1556_, 1, v___x_1600_);
lean_ctor_set(v___x_1556_, 0, v___y_1598_);
v___x_1602_ = v___x_1556_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___y_1598_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v___x_1600_);
v___x_1602_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v___x_1603_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9);
v___x_1604_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1604_, 0, v___x_1602_);
lean_ctor_set(v___x_1604_, 1, v___x_1603_);
v___x_1605_ = l_Lean_MessageData_ofName(v_mod_1518_);
v___x_1606_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1604_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
v___x_1607_ = l_Lean_Name_isAnonymous(v_hint_1520_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1608_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11);
v___x_1609_ = l_Lean_MessageData_ofName(v_hint_1520_);
v___x_1610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1608_);
lean_ctor_set(v___x_1610_, 1, v___x_1609_);
v___y_1590_ = v___x_1606_;
v___y_1591_ = v___x_1610_;
goto v___jp_1589_;
}
else
{
lean_object* v___x_1611_; 
lean_dec(v_hint_1520_);
v___x_1611_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
v___y_1590_ = v___x_1606_;
v___y_1591_ = v___x_1611_;
goto v___jp_1589_;
}
}
}
}
v___jp_1570_:
{
lean_object* v___x_1572_; lean_object* v_env_1573_; lean_object* v_nextMacroScope_1574_; lean_object* v_ngen_1575_; lean_object* v_auxDeclNGen_1576_; lean_object* v_traceState_1577_; lean_object* v_recordedDeps_1578_; lean_object* v_messages_1579_; lean_object* v_infoState_1580_; lean_object* v_snapshotTasks_1581_; lean_object* v_asyncMode_1582_; uint8_t v_logWrites_1583_; lean_object* v___x_1584_; 
v___x_1572_ = lean_st_ref_take(v___y_1571_);
v_env_1573_ = lean_ctor_get(v___x_1572_, 0);
lean_inc_ref(v_env_1573_);
v_nextMacroScope_1574_ = lean_ctor_get(v___x_1572_, 1);
lean_inc(v_nextMacroScope_1574_);
v_ngen_1575_ = lean_ctor_get(v___x_1572_, 2);
lean_inc_ref(v_ngen_1575_);
v_auxDeclNGen_1576_ = lean_ctor_get(v___x_1572_, 3);
lean_inc_ref(v_auxDeclNGen_1576_);
v_traceState_1577_ = lean_ctor_get(v___x_1572_, 4);
lean_inc_ref(v_traceState_1577_);
v_recordedDeps_1578_ = lean_ctor_get(v___x_1572_, 6);
lean_inc_ref(v_recordedDeps_1578_);
v_messages_1579_ = lean_ctor_get(v___x_1572_, 7);
lean_inc_ref(v_messages_1579_);
v_infoState_1580_ = lean_ctor_get(v___x_1572_, 8);
lean_inc_ref(v_infoState_1580_);
v_snapshotTasks_1581_ = lean_ctor_get(v___x_1572_, 9);
lean_inc_ref(v_snapshotTasks_1581_);
lean_dec(v___x_1572_);
v_asyncMode_1582_ = lean_ctor_get(v_toEnvExtension_1547_, 2);
v_logWrites_1583_ = lean_ctor_get_uint8(v_toEnvExtension_1547_, sizeof(void*)*6);
v___x_1584_ = lean_box(0);
if (v_logWrites_1583_ == 0)
{
lean_object* v___x_1585_; 
lean_inc_ref(v_toEnvExtension_1547_);
v___x_1585_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1547_, v_env_1573_, v___f_1568_, v_asyncMode_1582_, v___x_1550_, v___x_1569_);
v___y_1525_ = v_snapshotTasks_1581_;
v___y_1526_ = v_nextMacroScope_1574_;
v___y_1527_ = v___x_1584_;
v___y_1528_ = v___y_1571_;
v___y_1529_ = v_infoState_1580_;
v___y_1530_ = v_recordedDeps_1578_;
v___y_1531_ = v_messages_1579_;
v___y_1532_ = v_traceState_1577_;
v___y_1533_ = v_ngen_1575_;
v___y_1534_ = v_auxDeclNGen_1576_;
v___y_1535_ = v___x_1585_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
lean_inc_ref_n(v_toEnvExtension_1547_, 2);
v___x_1586_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1547_, v_env_1573_);
lean_dec_ref(v_env_1573_);
v___x_1587_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1547_, v___x_1586_, v___f_1568_, v_asyncMode_1582_, v___x_1550_, v___x_1569_);
v___y_1525_ = v_snapshotTasks_1581_;
v___y_1526_ = v_nextMacroScope_1574_;
v___y_1527_ = v___x_1584_;
v___y_1528_ = v___y_1571_;
v___y_1529_ = v_infoState_1580_;
v___y_1530_ = v_recordedDeps_1578_;
v___y_1531_ = v_messages_1579_;
v___y_1532_ = v_traceState_1577_;
v___y_1533_ = v_ngen_1575_;
v___y_1534_ = v_auxDeclNGen_1576_;
v___y_1535_ = v___x_1587_;
goto v___jp_1524_;
}
}
}
else
{
lean_object* v___x_1626_; uint8_t v_tag_1627_; 
lean_del_object(v___x_1560_);
lean_del_object(v___x_1556_);
lean_dec_ref_known(v_entry_1543_, 1);
lean_dec(v_hint_1520_);
lean_dec(v_mod_1518_);
v___x_1626_ = lean_box(0);
v_tag_1627_ = 0;
struct lean_results_1 _res = {v___x_1626_, v_tag_1627_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___boxed(lean_object* v_mod_1632_, lean_object* v_isMeta_1633_, lean_object* v_hint_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
uint8_t v_isMeta_boxed_1638_; lean_object* v_res_1639_; 
v_isMeta_boxed_1638_ = lean_unbox(v_isMeta_1633_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_mod_1632_, v_isMeta_boxed_1638_, v_hint_1634_, v___y_1635_, v___y_1636_);
v_res_1639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1639_, 0, _res.v0);
}
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
return v_res_1639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(lean_object* v_a_1640_, lean_object* v_x_1641_){
_start:
{
if (!lean_is_scalar(v_x_1641_))
{
lean_object* v_key_1643_; lean_object* v_value_1644_; lean_object* v_tail_1645_; uint8_t v___x_1646_; 
v_key_1643_ = lean_ctor_get(v_x_1641_, 0);
v_value_1644_ = lean_ctor_get(v_x_1641_, 1);
v_tail_1645_ = lean_ctor_get(v_x_1641_, 2);
v___x_1646_ = lean_name_eq(v_key_1643_, v_a_1640_);
if (v___x_1646_ == 0)
{
v_x_1641_ = v_tail_1645_;
goto _start;
}
else
{
lean_object* v___x_1648_; 
lean_inc(v_value_1644_);
v___x_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1648_, 0, v_value_1644_);
return v___x_1648_;
}
}
else
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_box(0);
return v___x_1642_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg___boxed(lean_object* v_a_1649_, lean_object* v_x_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_1649_, v_x_1650_);
lean_dec(v_x_1650_);
lean_dec(v_a_1649_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(lean_object* v_m_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v_buckets_1654_; lean_object* v___x_1655_; uint64_t v___y_1657_; 
v_buckets_1654_ = lean_ctor_get(v_m_1652_, 1);
v___x_1655_ = lean_array_get_size(v_buckets_1654_);
if (lean_obj_tag(v_a_1653_) == 0)
{
uint64_t v___x_1671_; 
v___x_1671_ = 1723ULL;
v___y_1657_ = v___x_1671_;
goto v___jp_1656_;
}
else
{
uint64_t v_hash_1672_; 
v_hash_1672_ = lean_ctor_get_uint64(v_a_1653_, sizeof(void*)*2);
v___y_1657_ = v_hash_1672_;
goto v___jp_1656_;
}
v___jp_1656_:
{
uint64_t v___x_1658_; uint64_t v___x_1659_; uint64_t v_fold_1660_; uint64_t v___x_1661_; uint64_t v___x_1662_; uint64_t v___x_1663_; size_t v___x_1664_; size_t v___x_1665_; size_t v___x_1666_; size_t v___x_1667_; size_t v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1658_ = 32ULL;
v___x_1659_ = lean_uint64_shift_right(v___y_1657_, v___x_1658_);
v_fold_1660_ = lean_uint64_xor(v___y_1657_, v___x_1659_);
v___x_1661_ = 16ULL;
v___x_1662_ = lean_uint64_shift_right(v_fold_1660_, v___x_1661_);
v___x_1663_ = lean_uint64_xor(v_fold_1660_, v___x_1662_);
v___x_1664_ = lean_uint64_to_usize(v___x_1663_);
v___x_1665_ = lean_usize_of_nat(v___x_1655_);
v___x_1666_ = ((size_t)1ULL);
v___x_1667_ = lean_usize_sub(v___x_1665_, v___x_1666_);
v___x_1668_ = lean_usize_land(v___x_1664_, v___x_1667_);
v___x_1669_ = lean_array_uget_borrowed(v_buckets_1654_, v___x_1668_);
v___x_1670_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_1653_, v___x_1669_);
return v___x_1670_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_m_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v_m_1673_, v_a_1674_);
lean_dec(v_a_1674_);
lean_dec_ref(v_m_1673_);
return v_res_1675_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(lean_object* v___x_1676_, lean_object* v_declName_1677_, lean_object* v_as_1678_, size_t v_sz_1679_, size_t v_i_1680_, lean_object* v_b_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
uint8_t v___x_1685_; 
v___x_1685_ = lean_usize_dec_lt(v_i_1680_, v_sz_1679_);
if (v___x_1685_ == 0)
{
uint8_t v_tag_1686_; 
lean_dec(v_declName_1677_);
v_tag_1686_ = 0;
struct lean_results_1 _res = {v_b_1681_, v_tag_1686_};
return _res;
}
else
{
lean_object* v___x_1687_; lean_object* v_modules_1688_; lean_object* v___x_1689_; lean_object* v_a_1690_; lean_object* v___x_1691_; lean_object* v_toImport_1692_; lean_object* v_module_1693_; lean_object* v___x_1694_; uint8_t v___x_1695_; lean_object* v___y_1696_; uint8_t v___y_1697_; 
v___x_1687_ = l_Lean_Environment_header(v___x_1676_);
v_modules_1688_ = lean_ctor_get(v___x_1687_, 3);
lean_inc_ref(v_modules_1688_);
lean_dec_ref(v___x_1687_);
v___x_1689_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_1690_ = lean_array_uget_borrowed(v_as_1678_, v_i_1680_);
v___x_1691_ = lean_array_get(v___x_1689_, v_modules_1688_, v_a_1690_);
lean_dec_ref(v_modules_1688_);
v_toImport_1692_ = lean_ctor_get(v___x_1691_, 0);
lean_inc_ref(v_toImport_1692_);
lean_dec(v___x_1691_);
v_module_1693_ = lean_ctor_get(v_toImport_1692_, 0);
lean_inc(v_module_1693_);
lean_dec_ref(v_toImport_1692_);
v___x_1694_ = lean_box(0);
v___x_1695_ = 0;
lean_inc(v_declName_1677_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_module_1693_, v___x_1695_, v_declName_1677_, v___y_1682_, v___y_1683_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
if (v___y_1697_ == 0)
{
size_t v___x_1698_; size_t v___x_1699_; 
lean_dec(v___y_1696_);
v___x_1698_ = ((size_t)1ULL);
v___x_1699_ = lean_usize_add(v_i_1680_, v___x_1698_);
v_i_1680_ = v___x_1699_;
v_b_1681_ = v___x_1694_;
goto _start;
}
else
{
lean_dec(v_declName_1677_);
struct lean_results_1 _res = {v___y_1696_, v___y_1697_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4___boxed(lean_object* v___x_1702_, lean_object* v_declName_1703_, lean_object* v_as_1704_, lean_object* v_sz_1705_, lean_object* v_i_1706_, lean_object* v_b_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_){
_start:
{
size_t v_sz_boxed_1711_; size_t v_i_boxed_1712_; lean_object* v_res_1713_; 
v_sz_boxed_1711_ = lean_unbox_usize(v_sz_1705_);
lean_dec(v_sz_1705_);
v_i_boxed_1712_ = lean_unbox_usize(v_i_1706_);
lean_dec(v_i_1706_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(v___x_1702_, v_declName_1703_, v_as_1704_, v_sz_boxed_1711_, v_i_boxed_1712_, v_b_1707_, v___y_1708_, v___y_1709_);
v_res_1713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1713_, 0, _res.v0);
}
lean_dec(v___y_1709_);
lean_dec_ref(v___y_1708_);
lean_dec_ref(v_as_1704_);
lean_dec_ref(v___x_1702_);
return v_res_1713_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1714_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0);
v___x_1716_ = lean_thunk_pure(v___x_1715_);
return v___x_1716_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1717_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1);
v___x_1718_ = lean_box(0);
v___x_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1718_);
lean_ctor_set(v___x_1719_, 1, v___x_1717_);
return v___x_1719_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1720_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__2);
v___x_1721_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1720_);
return v___x_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(lean_object* v_declName_1724_, uint8_t v_isMeta_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
lean_object* v___x_1729_; lean_object* v_env_1733_; lean_object* v___y_1735_; lean_object* v___x_1742_; 
v___x_1729_ = lean_st_ref_get(v___y_1727_);
v_env_1733_ = lean_ctor_get(v___x_1729_, 0);
lean_inc_ref(v_env_1733_);
lean_dec(v___x_1729_);
v___x_1742_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1733_, v_declName_1724_);
if (!lean_is_scalar(v___x_1742_))
{
lean_object* v_val_1743_; lean_object* v___x_1744_; lean_object* v_modules_1745_; lean_object* v___x_1746_; uint8_t v___x_1747_; 
v_val_1743_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_val_1743_);
lean_dec_ref_known(v___x_1742_, 1);
v___x_1744_ = l_Lean_Environment_header(v_env_1733_);
v_modules_1745_ = lean_ctor_get(v___x_1744_, 3);
lean_inc_ref(v_modules_1745_);
lean_dec_ref(v___x_1744_);
v___x_1746_ = lean_array_get_size(v_modules_1745_);
v___x_1747_ = lean_nat_dec_lt(v_val_1743_, v___x_1746_);
if (v___x_1747_ == 0)
{
lean_dec_ref(v_modules_1745_);
lean_dec(v_val_1743_);
lean_dec_ref(v_env_1733_);
lean_dec(v_declName_1724_);
goto v___jp_1730_;
}
else
{
lean_object* v___x_1748_; lean_object* v___x_1749_; uint8_t v___y_1751_; 
v___x_1748_ = lean_array_fget(v_modules_1745_, v_val_1743_);
lean_dec(v_val_1743_);
lean_dec_ref(v_modules_1745_);
v___x_1749_ = lean_st_ref_get(v___y_1727_);
if (v_isMeta_1725_ == 0)
{
lean_dec(v___x_1749_);
v___y_1751_ = v_isMeta_1725_;
goto v___jp_1750_;
}
else
{
lean_object* v_env_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v_env_1769_ = lean_ctor_get(v___x_1749_, 0);
lean_inc_ref(v_env_1769_);
lean_dec(v___x_1749_);
v___x_1770_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1769_, v_declName_1724_);
lean_inc(v_declName_1724_);
v___x_1771_ = l_Lean_isMarkedMeta(v_env_1769_, v_declName_1724_, v___x_1770_);
lean_dec(v___x_1770_);
lean_dec_ref(v_env_1769_);
if (v___x_1771_ == 0)
{
v___y_1751_ = v_isMeta_1725_;
goto v___jp_1750_;
}
else
{
uint8_t v___x_1772_; 
v___x_1772_ = 0;
v___y_1751_ = v___x_1772_;
goto v___jp_1750_;
}
}
v___jp_1750_:
{
lean_object* v_toImport_1752_; lean_object* v_module_1753_; lean_object* v___y_1754_; uint8_t v___y_1755_; 
v_toImport_1752_ = lean_ctor_get(v___x_1748_, 0);
lean_inc_ref(v_toImport_1752_);
lean_dec(v___x_1748_);
v_module_1753_ = lean_ctor_get(v_toImport_1752_, 0);
lean_inc(v_module_1753_);
lean_dec_ref(v_toImport_1752_);
lean_inc(v_declName_1724_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_module_1753_, v___y_1751_, v_declName_1724_, v___y_1726_, v___y_1727_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
lean_object* v___x_1756_; lean_object* v_toEnvExtension_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; uint8_t v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v_state_1763_; lean_object* v_snd_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
lean_dec(v___y_1754_);
v___x_1756_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1757_ = lean_ctor_get(v___x_1756_, 0);
v___x_1758_ = lean_box(1);
v___x_1759_ = lean_box(0);
v___x_1760_ = 0;
v___x_1761_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__3);
v___x_1762_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1761_, v_toEnvExtension_1757_, v_env_1733_, v___x_1758_, v___x_1759_, v___x_1760_);
v_state_1763_ = lean_ctor_get(v___x_1762_, 1);
lean_inc(v_state_1763_);
lean_dec(v___x_1762_);
v_snd_1764_ = lean_ctor_get(v_state_1763_, 1);
lean_inc(v_snd_1764_);
lean_dec(v_state_1763_);
v___x_1765_ = lean_thunk_get_own(v_snd_1764_);
lean_dec(v_snd_1764_);
v___x_1766_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v___x_1765_, v_declName_1724_);
lean_dec(v___x_1765_);
if (!lean_is_scalar(v___x_1766_))
{
lean_object* v_val_1768_; 
v_val_1768_ = lean_ctor_get(v___x_1766_, 0);
lean_inc(v_val_1768_);
lean_dec_ref_known(v___x_1766_, 1);
v___y_1735_ = v_val_1768_;
goto v___jp_1734_;
}
else
{
lean_object* v___x_1767_; 
v___x_1767_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__4));
v___y_1735_ = v___x_1767_;
goto v___jp_1734_;
}
}
else
{
lean_dec_ref(v_env_1733_);
lean_dec(v_declName_1724_);
struct lean_results_1 _res = {v___y_1754_, v___y_1755_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_1733_);
lean_dec(v_declName_1724_);
goto v___jp_1730_;
}
v___jp_1730_:
{
lean_object* v___x_1731_; uint8_t v_tag_1732_; 
v___x_1731_ = lean_box(0);
v_tag_1732_ = 0;
struct lean_results_1 _res = {v___x_1731_, v_tag_1732_};
return _res;
}
v___jp_1734_:
{
lean_object* v___x_1736_; size_t v_sz_1737_; size_t v___x_1738_; lean_object* v___y_1739_; uint8_t v___y_1740_; 
v___x_1736_ = lean_box(0);
v_sz_1737_ = lean_array_size(v___y_1735_);
v___x_1738_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(v_env_1733_, v_declName_1724_, v___y_1735_, v_sz_1737_, v___x_1738_, v___x_1736_, v___y_1726_, v___y_1727_);
v___y_1739_ = _res.v0;
v___y_1740_ = _res.v1;
}
lean_dec_ref(v___y_1735_);
lean_dec_ref(v_env_1733_);
if (v___y_1740_ == 0)
{
uint8_t v_tag_1741_; 
lean_dec(v___y_1739_);
v_tag_1741_ = 0;
struct lean_results_1 _res = {v___x_1736_, v_tag_1741_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1739_, v___y_1740_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___boxed(lean_object* v_declName_1773_, lean_object* v_isMeta_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
uint8_t v_isMeta_boxed_1778_; lean_object* v_res_1779_; 
v_isMeta_boxed_1778_ = lean_unbox(v_isMeta_1774_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(v_declName_1773_, v_isMeta_boxed_1778_, v___y_1775_, v___y_1776_);
v_res_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1779_, 0, _res.v0);
}
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
return v_res_1779_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(lean_object* v_as_x27_1780_, lean_object* v_b_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_){
_start:
{
if (!lean_is_scalar(v_as_x27_1780_))
{
lean_object* v_head_1786_; lean_object* v_tail_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; 
v_head_1786_ = lean_ctor_get(v_as_x27_1780_, 0);
v_tail_1787_ = lean_ctor_get(v_as_x27_1780_, 1);
v___x_1788_ = lean_box(0);
v___x_1789_ = 1;
lean_inc(v_head_1786_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(v_head_1786_, v___x_1789_, v___y_1782_, v___y_1783_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
lean_dec(v___y_1790_);
v_as_x27_1780_ = v_tail_1787_;
v_b_1781_ = v___x_1788_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1790_, v___y_1791_};
return _res;
}
}
else
{
uint8_t v_tag_1785_; 
v_tag_1785_ = 0;
struct lean_results_1 _res = {v_b_1781_, v_tag_1785_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg___boxed(lean_object* v_as_x27_1794_, lean_object* v_b_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v_res_1799_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_as_x27_1794_, v_b_1795_, v___y_1796_, v___y_1797_);
v_res_1799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1799_, 0, _res.v0);
}
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v_as_x27_1794_);
return v_res_1799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(lean_object* v_x_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v___x_1805_; lean_object* v_toCold_1806_; lean_object* v_env_1807_; lean_object* v_currRecDepth_1808_; lean_object* v_ref_1809_; lean_object* v_maxRecDepth_1810_; lean_object* v_currNamespace_1811_; lean_object* v_openDecls_1812_; lean_object* v_quotContext_1813_; lean_object* v_currMacroScope_1814_; lean_object* v___f_1815_; lean_object* v___f_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; lean_object* v___f_1820_; lean_object* v_methods_1821_; lean_object* v___x_1822_; lean_object* v_nextMacroScope_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1805_ = lean_st_ref_get(v___y_1803_);
v_toCold_1806_ = lean_ctor_get(v___y_1802_, 0);
v_env_1807_ = lean_ctor_get(v___x_1805_, 0);
lean_inc_ref_n(v_env_1807_, 4);
lean_dec(v___x_1805_);
v_currRecDepth_1808_ = lean_ctor_get(v___y_1802_, 1);
v_ref_1809_ = lean_ctor_get(v___y_1802_, 2);
v_maxRecDepth_1810_ = lean_ctor_get(v_toCold_1806_, 3);
v_currNamespace_1811_ = lean_ctor_get(v_toCold_1806_, 4);
v_openDecls_1812_ = lean_ctor_get(v_toCold_1806_, 5);
v_quotContext_1813_ = lean_ctor_get(v_toCold_1806_, 8);
v_currMacroScope_1814_ = lean_ctor_get(v_toCold_1806_, 9);
v___f_1815_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_1815_, 0, v_env_1807_);
v___f_1816_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_1816_, 0, v_env_1807_);
v___x_1817_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1802_);
lean_inc_n(v_currNamespace_1811_, 3);
v___f_1818_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1818_, 0, v_currNamespace_1811_);
lean_inc_n(v_openDecls_1812_, 2);
v___f_1819_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_1819_, 0, v_env_1807_);
lean_closure_set(v___f_1819_, 1, v___x_1817_);
lean_closure_set(v___f_1819_, 2, v_currNamespace_1811_);
lean_closure_set(v___f_1819_, 3, v_openDecls_1812_);
v___f_1820_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_1820_, 0, v_env_1807_);
lean_closure_set(v___f_1820_, 1, v_currNamespace_1811_);
lean_closure_set(v___f_1820_, 2, v_openDecls_1812_);
v_methods_1821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_1821_, 0, v___f_1816_);
lean_ctor_set(v_methods_1821_, 1, v___f_1818_);
lean_ctor_set(v_methods_1821_, 2, v___f_1815_);
lean_ctor_set(v_methods_1821_, 3, v___f_1820_);
lean_ctor_set(v_methods_1821_, 4, v___f_1819_);
v___x_1822_ = lean_st_ref_get(v___y_1803_);
v_nextMacroScope_1823_ = lean_ctor_get(v___x_1822_, 1);
lean_inc(v_nextMacroScope_1823_);
lean_dec(v___x_1822_);
lean_inc(v_ref_1809_);
lean_inc(v_maxRecDepth_1810_);
lean_inc(v_currRecDepth_1808_);
lean_inc(v_currMacroScope_1814_);
lean_inc(v_quotContext_1813_);
v___x_1824_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1824_, 0, v_methods_1821_);
lean_ctor_set(v___x_1824_, 1, v_quotContext_1813_);
lean_ctor_set(v___x_1824_, 2, v_currMacroScope_1814_);
lean_ctor_set(v___x_1824_, 3, v_currRecDepth_1808_);
lean_ctor_set(v___x_1824_, 4, v_maxRecDepth_1810_);
lean_ctor_set(v___x_1824_, 5, v_ref_1809_);
v___x_1825_ = lean_box(0);
v___x_1826_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1826_, 0, v_nextMacroScope_1823_);
lean_ctor_set(v___x_1826_, 1, v___x_1825_);
lean_ctor_set(v___x_1826_, 2, v___x_1825_);
v___x_1827_ = lean_apply_2(v_x_1801_, v___x_1824_, v___x_1826_);
if (lean_ptr_tag(v___x_1827_) == 0)
{
lean_object* v_a_1828_; lean_object* v_a_1829_; lean_object* v_macroScope_1830_; lean_object* v_traceMsgs_1831_; lean_object* v_expandedMacroDecls_1832_; lean_object* v___x_1833_; lean_object* v___y_1834_; uint8_t v___y_1835_; 
v_a_1828_ = lean_ctor_get(v___x_1827_, 1);
lean_inc(v_a_1828_);
v_a_1829_ = lean_ctor_get(v___x_1827_, 0);
lean_inc(v_a_1829_);
lean_dec_ref_known(v___x_1827_, 2);
v_macroScope_1830_ = lean_ctor_get(v_a_1828_, 0);
lean_inc(v_macroScope_1830_);
v_traceMsgs_1831_ = lean_ctor_get(v_a_1828_, 1);
lean_inc(v_traceMsgs_1831_);
v_expandedMacroDecls_1832_ = lean_ctor_get(v_a_1828_, 2);
lean_inc(v_expandedMacroDecls_1832_);
lean_dec(v_a_1828_);
v___x_1833_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_expandedMacroDecls_1832_, v___x_1833_, v___y_1802_, v___y_1803_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_1832_);
if (v___y_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v_env_1837_; lean_object* v_ngen_1838_; lean_object* v_auxDeclNGen_1839_; lean_object* v_traceState_1840_; lean_object* v_cache_1841_; lean_object* v_recordedDeps_1842_; lean_object* v_messages_1843_; lean_object* v_infoState_1844_; lean_object* v_snapshotTasks_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1858_; 
lean_dec(v___y_1834_);
v___x_1836_ = lean_st_ref_take(v___y_1803_);
v_env_1837_ = lean_ctor_get(v___x_1836_, 0);
v_ngen_1838_ = lean_ctor_get(v___x_1836_, 2);
v_auxDeclNGen_1839_ = lean_ctor_get(v___x_1836_, 3);
v_traceState_1840_ = lean_ctor_get(v___x_1836_, 4);
v_cache_1841_ = lean_ctor_get(v___x_1836_, 5);
v_recordedDeps_1842_ = lean_ctor_get(v___x_1836_, 6);
v_messages_1843_ = lean_ctor_get(v___x_1836_, 7);
v_infoState_1844_ = lean_ctor_get(v___x_1836_, 8);
v_snapshotTasks_1845_ = lean_ctor_get(v___x_1836_, 9);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1836_);
if (v_isSharedCheck_1858_ == 0)
{
lean_object* v_unused_1859_; 
v_unused_1859_ = lean_ctor_get(v___x_1836_, 1);
lean_dec(v_unused_1859_);
v___x_1847_ = v___x_1836_;
v_isShared_1848_ = v_isSharedCheck_1858_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_snapshotTasks_1845_);
lean_inc(v_infoState_1844_);
lean_inc(v_messages_1843_);
lean_inc(v_recordedDeps_1842_);
lean_inc(v_cache_1841_);
lean_inc(v_traceState_1840_);
lean_inc(v_auxDeclNGen_1839_);
lean_inc(v_ngen_1838_);
lean_inc(v_env_1837_);
lean_dec(v___x_1836_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1858_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1850_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 1, v_macroScope_1830_);
v___x_1850_ = v___x_1847_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_env_1837_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v_macroScope_1830_);
lean_ctor_set(v_reuseFailAlloc_1857_, 2, v_ngen_1838_);
lean_ctor_set(v_reuseFailAlloc_1857_, 3, v_auxDeclNGen_1839_);
lean_ctor_set(v_reuseFailAlloc_1857_, 4, v_traceState_1840_);
lean_ctor_set(v_reuseFailAlloc_1857_, 5, v_cache_1841_);
lean_ctor_set(v_reuseFailAlloc_1857_, 6, v_recordedDeps_1842_);
lean_ctor_set(v_reuseFailAlloc_1857_, 7, v_messages_1843_);
lean_ctor_set(v_reuseFailAlloc_1857_, 8, v_infoState_1844_);
lean_ctor_set(v_reuseFailAlloc_1857_, 9, v_snapshotTasks_1845_);
v___x_1850_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___y_1853_; uint8_t v___y_1854_; 
v___x_1851_ = lean_st_ref_put(v___y_1803_, v___x_1850_);
v___x_1852_ = l_List_reverse___redArg(v_traceMsgs_1831_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(v___x_1852_, v___y_1802_, v___y_1803_);
v___y_1853_ = _res.v0;
v___y_1854_ = _res.v1;
}
if (v___y_1854_ == 0)
{
uint8_t v_tag_1855_; 
lean_dec(v___y_1853_);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v_a_1829_, v_tag_1855_};
return _res;
}
else
{
uint8_t v_tag_1856_; 
lean_dec(v_a_1829_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1853_, v_tag_1856_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1860_; 
lean_dec(v_traceMsgs_1831_);
lean_dec(v_macroScope_1830_);
lean_dec(v_a_1829_);
v_tag_1860_ = 1;
struct lean_results_1 _res = {v___y_1834_, v_tag_1860_};
return _res;
}
}
else
{
lean_object* v_a_1861_; 
v_a_1861_ = lean_ctor_get(v___x_1827_, 0);
lean_inc(v_a_1861_);
lean_dec_ref_known(v___x_1827_, 2);
if (!lean_is_scalar(v_a_1861_))
{
lean_object* v_a_1862_; lean_object* v_a_1863_; lean_object* v___x_1864_; uint8_t v___x_1865_; 
v_a_1862_ = lean_ctor_get(v_a_1861_, 0);
lean_inc(v_a_1862_);
v_a_1863_ = lean_ctor_get(v_a_1861_, 1);
lean_inc_ref(v_a_1863_);
lean_dec_ref_known(v_a_1861_, 2);
v___x_1864_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0));
v___x_1865_ = lean_string_dec_eq(v_a_1863_, v___x_1864_);
if (v___x_1865_ == 0)
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___y_1868_; uint8_t v___y_1869_; 
v___x_1866_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1866_, 0, v_a_1863_);
v___x_1867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1866_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_a_1862_, v___x_1867_, v___y_1802_, v___y_1803_);
v___y_1868_ = _res.v0;
v___y_1869_ = _res.v1;
}
lean_dec(v_a_1862_);
struct lean_results_1 _res = {v___y_1868_, v___y_1869_};
return _res;
}
else
{
lean_dec_ref(v_a_1863_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_a_1862_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___boxed(lean_object* v_x_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v_res_1878_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v_x_1874_, v___y_1875_, v___y_1876_);
v_res_1878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1878_, 0, _res.v0);
}
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
return v_res_1878_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(lean_object* v_stx_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v___y_1889_; lean_object* v_a_1890_; lean_object* v___x_1894_; lean_object* v_env_1898_; lean_object* v___x_1899_; lean_object* v_toEnvExtension_1900_; lean_object* v_asyncMode_1901_; lean_object* v___x_1902_; uint8_t v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v_state_1906_; lean_object* v_snd_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1894_ = lean_st_ref_get(v_a_1886_);
v_env_1898_ = lean_ctor_get(v___x_1894_, 0);
lean_inc_ref(v_env_1898_);
lean_dec(v___x_1894_);
v___x_1899_ = l_Lean_Elab_deprecatedSyntaxReplacementExt;
v_toEnvExtension_1900_ = lean_ctor_get(v___x_1899_, 0);
v_asyncMode_1901_ = lean_ctor_get(v_toEnvExtension_1900_, 2);
v___x_1902_ = lean_box(0);
v___x_1903_ = 0;
v___x_1904_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_1905_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1904_, v_toEnvExtension_1900_, v_env_1898_, v_asyncMode_1901_, v___x_1902_, v___x_1903_);
v_state_1906_ = lean_ctor_get(v___x_1905_, 1);
lean_inc(v_state_1906_);
lean_dec(v___x_1905_);
v_snd_1907_ = lean_ctor_get(v_state_1906_, 1);
lean_inc(v_snd_1907_);
lean_dec(v_state_1906_);
v___x_1908_ = lean_thunk_get_own(v_snd_1907_);
lean_dec(v_snd_1907_);
lean_inc(v_stx_1884_);
v___x_1909_ = l_Lean_Syntax_getKind(v_stx_1884_);
v___x_1910_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1908_, v___x_1909_);
lean_dec(v___x_1908_);
if (lean_obj_tag(v___x_1910_) == 1)
{
lean_object* v_val_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; uint8_t v___x_1915_; 
v_val_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_val_1911_);
lean_dec_ref_known(v___x_1910_, 1);
v___x_1912_ = l_Lean_Parser_getSyntaxNodeKindCategories(v_env_1898_, v___x_1909_);
lean_dec_ref(v_env_1898_);
v___x_1913_ = lean_array_get_size(v___x_1912_);
v___x_1914_ = lean_unsigned_to_nat(1u);
v___x_1915_ = lean_nat_dec_eq(v___x_1913_, v___x_1914_);
if (v___x_1915_ == 0)
{
lean_object* v___x_1916_; uint8_t v_tag_1917_; 
lean_dec_ref(v___x_1912_);
lean_dec(v_val_1911_);
lean_dec(v_stx_1884_);
v___x_1916_ = l_Lean_MessageData_nil;
v_tag_1917_ = 0;
struct lean_results_1 _res = {v___x_1916_, v_tag_1917_};
return _res;
}
else
{
lean_object* v___x_1918_; 
v___x_1918_ = l_Lean_Syntax_getRange_x3f(v_stx_1884_, v___x_1915_);
if (lean_obj_tag(v___x_1918_) == 1)
{
lean_object* v_toCold_1919_; lean_object* v_val_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1983_; 
v_toCold_1919_ = lean_ctor_get(v_a_1885_, 0);
v_val_1920_ = lean_ctor_get(v___x_1918_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v___x_1918_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1922_ = v___x_1918_;
v_isShared_1923_ = v_isSharedCheck_1983_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_val_1920_);
lean_dec(v___x_1918_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1983_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v_currRecDepth_1924_; lean_object* v_ref_1925_; uint16_t v_optionFlags_1926_; uint8_t v_suppressElabErrors_1927_; uint8_t v_checkDeprecated_1928_; uint8_t v_isRecordingDeps_1929_; lean_object* v_fileMap_1930_; lean_object* v___x_1931_; 
v_currRecDepth_1924_ = lean_ctor_get(v_a_1885_, 1);
v_ref_1925_ = lean_ctor_get(v_a_1885_, 2);
v_optionFlags_1926_ = lean_ctor_get_uint16(v_a_1885_, sizeof(void*)*3);
v_suppressElabErrors_1927_ = lean_ctor_get_uint8(v_a_1885_, sizeof(void*)*3 + 2);
v_checkDeprecated_1928_ = lean_ctor_get_uint8(v_a_1885_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1929_ = lean_ctor_get_uint8(v_a_1885_, sizeof(void*)*3 + 4);
v_fileMap_1930_ = lean_ctor_get(v_toCold_1919_, 1);
v___x_1931_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1884_, v___x_1915_, v___x_1915_);
if (!lean_is_scalar(v___x_1931_))
{
lean_object* v_val_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1982_; 
v_val_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1982_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1982_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1982_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_val_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1982_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v_str_1936_; lean_object* v_source_1937_; uint8_t v___x_1938_; 
v_str_1936_ = lean_ctor_get(v_val_1932_, 0);
lean_inc_ref(v_str_1936_);
lean_dec(v_val_1932_);
v_source_1937_ = lean_ctor_get(v_fileMap_1930_, 0);
v___x_1938_ = lean_string_dec_eq(v_str_1936_, v_source_1937_);
lean_dec_ref(v_str_1936_);
if (v___x_1938_ == 0)
{
lean_del_object(v___x_1934_);
lean_del_object(v___x_1922_);
lean_dec(v_val_1920_);
lean_dec_ref(v___x_1912_);
lean_dec(v_val_1911_);
lean_dec(v_stx_1884_);
goto v___jp_1895_;
}
else
{
lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___f_1941_; lean_object* v___x_1942_; 
v___x_1939_ = lean_box(v___x_1903_);
v___x_1940_ = lean_box(v___x_1938_);
v___f_1941_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1941_, 0, v___x_1939_);
lean_closure_set(v___f_1941_, 1, v___x_1940_);
lean_inc(v_stx_1884_);
v___x_1942_ = l_Lean_Syntax_find_x3f(v_stx_1884_, v___f_1941_);
if (!lean_is_scalar(v___x_1942_))
{
lean_object* v___x_1980_; uint8_t v_tag_1981_; 
lean_dec_ref_known(v___x_1942_, 1);
lean_del_object(v___x_1934_);
lean_del_object(v___x_1922_);
lean_dec(v_val_1920_);
lean_dec_ref(v___x_1912_);
lean_dec(v_val_1911_);
lean_dec(v_stx_1884_);
v___x_1980_ = l_Lean_MessageData_nil;
v_tag_1981_ = 0;
struct lean_results_1 _res = {v___x_1980_, v_tag_1981_};
return _res;
}
else
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___y_1945_; uint8_t v___y_1946_; 
v___x_1943_ = lean_unsigned_to_nat(0u);
v___x_1944_ = lean_array_fget(v___x_1912_, v___x_1943_);
lean_dec_ref(v___x_1912_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(v_val_1911_, v_a_1885_, v_a_1886_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
if (v___y_1946_ == 0)
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v_ref_1949_; lean_object* v___x_1950_; lean_object* v___y_1951_; uint8_t v___y_1952_; 
lean_inc(v_stx_1884_);
v___x_1947_ = l_Lean_Syntax_unsetTrailing(v_stx_1884_);
v___x_1948_ = lean_apply_1(v___y_1945_, v___x_1947_);
v_ref_1949_ = l_Lean_replaceRef(v_stx_1884_, v_ref_1925_);
lean_inc(v_currRecDepth_1924_);
lean_inc_ref(v_toCold_1919_);
v___x_1950_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1950_, 0, v_toCold_1919_);
lean_ctor_set(v___x_1950_, 1, v_currRecDepth_1924_);
lean_ctor_set(v___x_1950_, 2, v_ref_1949_);
lean_ctor_set_uint16(v___x_1950_, sizeof(void*)*3, v_optionFlags_1926_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*3 + 2, v_suppressElabErrors_1927_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*3 + 3, v_checkDeprecated_1928_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*3 + 4, v_isRecordingDeps_1929_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v___x_1948_, v___x_1950_, v_a_1886_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
lean_dec_ref_known(v___x_1950_, 3);
if (v___y_1952_ == 0)
{
lean_object* v___x_1953_; lean_object* v___y_1954_; uint8_t v___y_1955_; 
v___x_1953_ = l_Lean_Syntax_eraseQuoteMacroScopes(v___y_1951_);
lean_inc(v_stx_1884_);
{
struct lean_results_1 _res = l_Lean_Elab_DeprecatedSyntax_formatReplacement(v___x_1944_, v_stx_1884_, v___x_1953_, v_val_1920_, v_a_1885_, v_a_1886_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
if (v___y_1955_ == 0)
{
lean_object* v___x_1956_; lean_object* v___x_1958_; 
v___x_1956_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2));
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 0, v___y_1954_);
v___x_1958_ = v___x_1922_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___y_1954_);
v___x_1958_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1966_; 
v___x_1959_ = lean_box(0);
v___x_1960_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1958_);
lean_ctor_set(v___x_1960_, 1, v___x_1959_);
lean_ctor_set(v___x_1960_, 2, v___x_1959_);
lean_ctor_set(v___x_1960_, 3, v___x_1959_);
lean_ctor_set(v___x_1960_, 4, v___x_1959_);
lean_ctor_set(v___x_1960_, 5, v___x_1959_);
v___x_1961_ = 0;
v___x_1962_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1962_, 0, v___x_1960_);
lean_ctor_set(v___x_1962_, 1, v___x_1942_);
lean_ctor_set(v___x_1962_, 2, v___x_1942_);
lean_ctor_set_uint8(v___x_1962_, sizeof(void*)*3, v___x_1961_);
v___x_1963_ = lean_mk_empty_array_with_capacity(v___x_1914_);
v___x_1964_ = lean_array_push(v___x_1963_, v___x_1962_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 0, v_stx_1884_);
v___x_1966_ = v___x_1934_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1969_; 
v_reuseFailAlloc_1969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1969_, 0, v_stx_1884_);
v___x_1966_ = v_reuseFailAlloc_1969_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
lean_object* v___x_1967_; 
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_1956_, v___x_1964_, v___x_1966_, v___x_1959_, v___x_1903_, v_a_1885_, v_a_1886_);
v___x_1967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1967_, 0, _res.v0);
}
lean_dec_ref(v___x_1964_);
if (lean_ptr_tag(v___x_1967_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1967_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1967_);
lean_dec_ref(v___x_1967_);
return _res;
}
else
{
lean_object* v_a_1968_; 
v_a_1968_ = lean_ctor_get(v___x_1967_, 0);
lean_inc(v_a_1968_);
v___y_1889_ = v___x_1967_;
v_a_1890_ = v_a_1968_;
goto v___jp_1888_;
}
}
}
}
else
{
lean_object* v___x_1972_; 
lean_del_object(v___x_1934_);
lean_dec(v_stx_1884_);
lean_inc(v___y_1954_);
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 0, v___y_1954_);
v___x_1972_ = v___x_1922_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___y_1954_);
v___x_1972_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
v___y_1889_ = v___x_1972_;
v_a_1890_ = v___y_1954_;
goto v___jp_1888_;
}
}
}
else
{
lean_object* v___x_1975_; 
lean_dec(v___x_1944_);
lean_del_object(v___x_1934_);
lean_dec(v_val_1920_);
lean_dec(v_stx_1884_);
lean_inc(v___y_1951_);
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 0, v___y_1951_);
v___x_1975_ = v___x_1922_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v___y_1951_);
v___x_1975_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
v___y_1889_ = v___x_1975_;
v_a_1890_ = v___y_1951_;
goto v___jp_1888_;
}
}
}
else
{
lean_object* v___x_1978_; 
lean_dec(v___x_1944_);
lean_del_object(v___x_1934_);
lean_dec(v_val_1920_);
lean_dec(v_stx_1884_);
lean_inc(v___y_1945_);
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 0, v___y_1945_);
v___x_1978_ = v___x_1922_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v___y_1945_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
v___y_1889_ = v___x_1978_;
v_a_1890_ = v___y_1945_;
goto v___jp_1888_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_1922_);
lean_dec(v_val_1920_);
lean_dec_ref(v___x_1912_);
lean_dec(v_val_1911_);
lean_dec(v_stx_1884_);
goto v___jp_1895_;
}
}
}
else
{
lean_object* v___x_1984_; uint8_t v_tag_1985_; 
lean_dec(v___x_1918_);
lean_dec_ref(v___x_1912_);
lean_dec(v_val_1911_);
lean_dec(v_stx_1884_);
v___x_1984_ = l_Lean_MessageData_nil;
v_tag_1985_ = 0;
struct lean_results_1 _res = {v___x_1984_, v_tag_1985_};
return _res;
}
}
}
else
{
lean_object* v___x_1986_; uint8_t v_tag_1987_; 
lean_dec(v___x_1910_);
lean_dec(v___x_1909_);
lean_dec_ref(v_env_1898_);
lean_dec(v_stx_1884_);
v___x_1986_ = l_Lean_MessageData_nil;
v_tag_1987_ = 0;
struct lean_results_1 _res = {v___x_1986_, v_tag_1987_};
return _res;
}
v___jp_1888_:
{
uint8_t v___x_1891_; 
v___x_1891_ = l_Lean_Exception_isInterrupt(v_a_1890_);
lean_dec_ref(v_a_1890_);
if (v___x_1891_ == 0)
{
lean_object* v___x_1892_; uint8_t v_tag_1893_; 
lean_dec_ref(v___y_1889_);
v___x_1892_ = l_Lean_MessageData_nil;
v_tag_1893_ = 0;
struct lean_results_1 _res = {v___x_1892_, v_tag_1893_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1889_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1889_);
lean_dec_ref(v___y_1889_);
return _res;
}
}
v___jp_1895_:
{
lean_object* v___x_1896_; uint8_t v_tag_1897_; 
v___x_1896_ = l_Lean_MessageData_nil;
v_tag_1897_ = 0;
struct lean_results_1 _res = {v___x_1896_, v_tag_1897_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___boxed(lean_object* v_stx_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_){
_start:
{
lean_object* v_res_1992_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_1988_, v_a_1989_, v_a_1990_);
v_res_1992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1992_, 0, _res.v0);
}
lean_dec(v_a_1990_);
lean_dec_ref(v_a_1989_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(lean_object* v_00_u03b1_1993_, lean_object* v_x_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v___x_1997_; 
v___x_1997_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v_x_1994_, v___y_1996_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1998_, lean_object* v_x_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(v_00_u03b1_1998_, v_x_1999_, v___y_2000_, v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec_ref(v_x_1999_);
return v_res_2002_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(lean_object* v_00_u03b1_2003_, lean_object* v_ref_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_ref_2004_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___boxed(lean_object* v_00_u03b1_2010_, lean_object* v_ref_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v_res_2015_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(v_00_u03b1_2010_, v_ref_2011_, v___y_2012_, v___y_2013_);
v_res_2015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2015_, 0, _res.v0);
}
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
return v_res_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(lean_object* v_00_u03b1_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___boxed(lean_object* v_00_u03b1_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_){
_start:
{
lean_object* v_res_2026_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(v_00_u03b1_2022_, v___y_2023_, v___y_2024_);
v_res_2026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2026_, 0, _res.v0);
}
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
return v_res_2026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(lean_object* v_00_u03b1_2027_, lean_object* v_x_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v_x_2028_, v___y_2029_, v___y_2030_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___boxed(lean_object* v_00_u03b1_2034_, lean_object* v_x_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
lean_object* v_res_2039_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(v_00_u03b1_2034_, v_x_2035_, v___y_2036_, v___y_2037_);
v_res_2039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2039_, 0, _res.v0);
}
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
return v_res_2039_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(lean_object* v_as_2040_, lean_object* v_as_x27_2041_, lean_object* v_b_2042_, lean_object* v_a_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_as_x27_2041_, v_b_2042_, v___y_2044_, v___y_2045_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___boxed(lean_object* v_as_2049_, lean_object* v_as_x27_2050_, lean_object* v_b_2051_, lean_object* v_a_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(v_as_2049_, v_as_x27_2050_, v_b_2051_, v_a_2052_, v___y_2053_, v___y_2054_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
lean_dec(v_as_x27_2050_);
lean_dec(v_as_2049_);
return v_res_2056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(lean_object* v_00_u03b1_2057_, lean_object* v_ref_2058_, lean_object* v_msg_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_ref_2058_, v_msg_2059_, v___y_2060_, v___y_2061_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___boxed(lean_object* v_00_u03b1_2065_, lean_object* v_ref_2066_, lean_object* v_msg_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
lean_object* v_res_2071_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(v_00_u03b1_2065_, v_ref_2066_, v_msg_2067_, v___y_2068_, v___y_2069_);
v_res_2071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2071_, 0, _res.v0);
}
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v_ref_2066_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_2072_, lean_object* v_m_2073_, lean_object* v_a_2074_){
_start:
{
lean_object* v___x_2075_; 
v___x_2075_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v_m_2073_, v_a_2074_);
return v___x_2075_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2076_, lean_object* v_m_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v_res_2079_; 
v_res_2079_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(v_00_u03b2_2076_, v_m_2077_, v_a_2078_);
lean_dec(v_a_2078_);
lean_dec_ref(v_m_2077_);
return v_res_2079_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_2080_, lean_object* v_x_2081_, lean_object* v_x_2082_){
_start:
{
uint8_t v___x_2083_; 
v___x_2083_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v_x_2081_, v_x_2082_);
return v___x_2083_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_2084_, lean_object* v_x_2085_, lean_object* v_x_2086_){
_start:
{
uint8_t v_res_2087_; lean_object* v_r_2088_; 
v_res_2087_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(v_00_u03b2_2084_, v_x_2085_, v_x_2086_);
lean_dec_ref(v_x_2086_);
lean_dec_ref(v_x_2085_);
v_r_2088_ = lean_box(v_res_2087_);
return v_r_2088_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(lean_object* v_00_u03b2_2089_, lean_object* v_a_2090_, lean_object* v_x_2091_){
_start:
{
lean_object* v___x_2092_; 
v___x_2092_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_2090_, v_x_2091_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2093_, lean_object* v_a_2094_, lean_object* v_x_2095_){
_start:
{
lean_object* v_res_2096_; 
v_res_2096_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(v_00_u03b2_2093_, v_a_2094_, v_x_2095_);
lean_dec(v_x_2095_);
lean_dec(v_a_2094_);
return v_res_2096_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_2097_, lean_object* v_x_2098_, size_t v_x_2099_, lean_object* v_x_2100_){
_start:
{
uint8_t v___x_2101_; 
v___x_2101_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_2098_, v_x_2099_, v_x_2100_);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2102_, lean_object* v_x_2103_, lean_object* v_x_2104_, lean_object* v_x_2105_){
_start:
{
size_t v_x_10131__boxed_2106_; uint8_t v_res_2107_; lean_object* v_r_2108_; 
v_x_10131__boxed_2106_ = lean_unbox_usize(v_x_2104_);
lean_dec(v_x_2104_);
v_res_2107_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(v_00_u03b2_2102_, v_x_2103_, v_x_10131__boxed_2106_, v_x_2105_);
lean_dec_ref(v_x_2105_);
lean_dec_ref(v_x_2103_);
v_r_2108_ = lean_box(v_res_2107_);
return v_r_2108_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(lean_object* v_00_u03b2_2109_, lean_object* v_keys_2110_, lean_object* v_vals_2111_, lean_object* v_heq_2112_, lean_object* v_k_2113_, uint8_t v_miss_2114_, size_t v_i_2115_){
_start:
{
uint8_t v___x_2116_; 
v___x_2116_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_keys_2110_, v_k_2113_, v_miss_2114_, v_i_2115_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___boxed(lean_object* v_00_u03b2_2117_, lean_object* v_keys_2118_, lean_object* v_vals_2119_, lean_object* v_heq_2120_, lean_object* v_k_2121_, lean_object* v_miss_2122_, lean_object* v_i_2123_){
_start:
{
uint8_t v_miss_boxed_2124_; size_t v_i_boxed_2125_; uint8_t v_res_2126_; lean_object* v_r_2127_; 
v_miss_boxed_2124_ = lean_unbox(v_miss_2122_);
v_i_boxed_2125_ = lean_unbox_usize(v_i_2123_);
lean_dec(v_i_2123_);
v_res_2126_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(v_00_u03b2_2117_, v_keys_2118_, v_vals_2119_, v_heq_2120_, v_k_2121_, v_miss_boxed_2124_, v_i_boxed_2125_);
lean_dec_ref(v_k_2121_);
lean_dec_ref(v_vals_2119_);
lean_dec_ref(v_keys_2118_);
v_r_2127_ = lean_box(v_res_2126_);
return v_r_2127_;
}
}
static lean_object* _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1(void){
_start:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; 
v___x_2129_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0));
v___x_2130_ = l_Lean_stringToMessageData(v___x_2129_);
return v___x_2130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(lean_object* v_entry_2131_){
_start:
{
lean_object* v_text_x3f_2132_; 
v_text_x3f_2132_ = lean_ctor_get(v_entry_2131_, 1);
lean_inc(v_text_x3f_2132_);
lean_dec_ref(v_entry_2131_);
if (!lean_is_scalar(v_text_x3f_2132_))
{
lean_object* v_val_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v_val_2134_ = lean_ctor_get(v_text_x3f_2132_, 0);
lean_inc(v_val_2134_);
lean_dec_ref_known(v_text_x3f_2132_, 1);
v___x_2135_ = lean_obj_once(&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1, &l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1_once, _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1);
v___x_2136_ = l_Lean_stringToMessageData(v_val_2134_);
v___x_2137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2135_);
lean_ctor_set(v___x_2137_, 1, v___x_2136_);
return v___x_2137_;
}
else
{
lean_object* v___x_2133_; 
v___x_2133_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
return v___x_2133_;
}
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2138_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_2139_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(lean_object* v_o_2140_, lean_object* v___y_2141_){
_start:
{
lean_object* v___x_2143_; lean_object* v_env_2144_; lean_object* v___x_2145_; lean_object* v_toEnvExtension_2146_; lean_object* v_asyncMode_2147_; lean_object* v___x_2148_; uint8_t v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v_state_2152_; lean_object* v_merged_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2161_; 
v___x_2143_ = lean_st_ref_get(v___y_2141_);
v_env_2144_ = lean_ctor_get(v___x_2143_, 0);
lean_inc_ref(v_env_2144_);
lean_dec(v___x_2143_);
v___x_2145_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_2146_ = lean_ctor_get(v___x_2145_, 0);
v_asyncMode_2147_ = lean_ctor_get(v_toEnvExtension_2146_, 2);
v___x_2148_ = lean_box(0);
v___x_2149_ = 0;
v___x_2150_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___closed__0);
v___x_2151_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2150_, v_toEnvExtension_2146_, v_env_2144_, v_asyncMode_2147_, v___x_2148_, v___x_2149_);
lean_dec_ref(v_env_2144_);
v_state_2152_ = lean_ctor_get(v___x_2151_, 1);
lean_inc(v_state_2152_);
lean_dec(v___x_2151_);
v_merged_2153_ = lean_ctor_get(v_state_2152_, 0);
v_isSharedCheck_2161_ = !lean_is_exclusive(v_state_2152_);
if (v_isSharedCheck_2161_ == 0)
{
lean_object* v_unused_2162_; 
v_unused_2162_ = lean_ctor_get(v_state_2152_, 1);
lean_dec(v_unused_2162_);
v___x_2155_ = v_state_2152_;
v_isShared_2156_ = v_isSharedCheck_2161_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_merged_2153_);
lean_dec(v_state_2152_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2161_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2158_; 
if (v_isShared_2156_ == 0)
{
lean_ctor_set(v___x_2155_, 1, v_merged_2153_);
lean_ctor_set(v___x_2155_, 0, v_o_2140_);
v___x_2158_ = v___x_2155_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v_o_2140_);
lean_ctor_set(v_reuseFailAlloc_2160_, 1, v_merged_2153_);
v___x_2158_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
uint8_t v_tag_2159_; 
v_tag_2159_ = 0;
struct lean_results_1 _res = {v___x_2158_, v_tag_2159_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___boxed(lean_object* v_o_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
lean_object* v_res_2166_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v_o_2163_, v___y_2164_);
v_res_2166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2166_, 0, _res.v0);
}
lean_dec(v___y_2164_);
return v_res_2166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
lean_object* v___x_2170_; 
v___x_2170_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2167_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v___x_2170_, v___y_2168_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0___boxed(lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
lean_object* v_res_2176_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v___y_2173_, v___y_2174_);
v_res_2176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2176_, 0, _res.v0);
}
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
return v_res_2176_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(uint8_t v_suppressElabErrors_2183_, lean_object* v_x_2184_){
_start:
{
if (lean_obj_tag(v_x_2184_) == 1)
{
lean_object* v_pre_2185_; 
v_pre_2185_ = lean_ctor_get(v_x_2184_, 0);
switch(lean_obj_tag(v_pre_2185_))
{
case 1:
{
lean_object* v_pre_2186_; 
v_pre_2186_ = lean_ctor_get(v_pre_2185_, 0);
switch(lean_obj_tag(v_pre_2186_))
{
case 0:
{
lean_object* v_str_2187_; lean_object* v_str_2188_; lean_object* v___x_2189_; uint8_t v___x_2190_; 
v_str_2187_ = lean_ctor_get(v_x_2184_, 1);
v_str_2188_ = lean_ctor_get(v_pre_2185_, 1);
v___x_2189_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_));
v___x_2190_ = lean_string_dec_eq(v_str_2188_, v___x_2189_);
if (v___x_2190_ == 0)
{
lean_object* v___x_2191_; uint8_t v___x_2192_; 
v___x_2191_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__0));
v___x_2192_ = lean_string_dec_eq(v_str_2188_, v___x_2191_);
if (v___x_2192_ == 0)
{
return v___x_2192_;
}
else
{
lean_object* v___x_2193_; uint8_t v___x_2194_; 
v___x_2193_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__1));
v___x_2194_ = lean_string_dec_eq(v_str_2187_, v___x_2193_);
if (v___x_2194_ == 0)
{
return v___x_2194_;
}
else
{
return v_suppressElabErrors_2183_;
}
}
}
else
{
lean_object* v___x_2195_; uint8_t v___x_2196_; 
v___x_2195_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__2));
v___x_2196_ = lean_string_dec_eq(v_str_2187_, v___x_2195_);
if (v___x_2196_ == 0)
{
return v___x_2196_;
}
else
{
return v_suppressElabErrors_2183_;
}
}
}
case 1:
{
lean_object* v_pre_2197_; 
v_pre_2197_ = lean_ctor_get(v_pre_2186_, 0);
if (lean_obj_tag(v_pre_2197_) == 0)
{
lean_object* v_str_2198_; lean_object* v_str_2199_; lean_object* v_str_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; 
v_str_2198_ = lean_ctor_get(v_x_2184_, 1);
v_str_2199_ = lean_ctor_get(v_pre_2185_, 1);
v_str_2200_ = lean_ctor_get(v_pre_2186_, 1);
v___x_2201_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__3));
v___x_2202_ = lean_string_dec_eq(v_str_2200_, v___x_2201_);
if (v___x_2202_ == 0)
{
return v___x_2202_;
}
else
{
lean_object* v___x_2203_; uint8_t v___x_2204_; 
v___x_2203_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__4));
v___x_2204_ = lean_string_dec_eq(v_str_2199_, v___x_2203_);
if (v___x_2204_ == 0)
{
return v___x_2204_;
}
else
{
lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2205_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__5));
v___x_2206_ = lean_string_dec_eq(v_str_2198_, v___x_2205_);
if (v___x_2206_ == 0)
{
return v___x_2206_;
}
else
{
return v_suppressElabErrors_2183_;
}
}
}
}
else
{
uint8_t v___x_2207_; 
v___x_2207_ = 0;
return v___x_2207_;
}
}
default: 
{
uint8_t v___x_2208_; 
v___x_2208_ = 0;
return v___x_2208_;
}
}
}
case 0:
{
lean_object* v_str_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v_str_2209_ = lean_ctor_get(v_x_2184_, 1);
v___x_2210_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0));
v___x_2211_ = lean_string_dec_eq(v_str_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
return v___x_2211_;
}
else
{
return v_suppressElabErrors_2183_;
}
}
default: 
{
uint8_t v___x_2212_; 
v___x_2212_ = 0;
return v___x_2212_;
}
}
}
else
{
uint8_t v___x_2213_; 
v___x_2213_ = 0;
return v___x_2213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed(lean_object* v_suppressElabErrors_2214_, lean_object* v_x_2215_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2216_; uint8_t v_res_2217_; lean_object* v_r_2218_; 
v_suppressElabErrors_boxed_2216_ = lean_unbox(v_suppressElabErrors_2214_);
v_res_2217_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(v_suppressElabErrors_boxed_2216_, v_x_2215_);
lean_dec(v_x_2215_);
v_r_2218_ = lean_box(v_res_2217_);
return v_r_2218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(lean_object* v_ref_2219_, lean_object* v_msgData_2220_, uint8_t v_severity_2221_, uint8_t v_isSilent_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_){
_start:
{
lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; uint8_t v___y_2230_; uint8_t v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v_toCold_2234_; lean_object* v___y_2235_; lean_object* v___y_2264_; lean_object* v___y_2265_; uint8_t v___y_2266_; lean_object* v___y_2267_; uint8_t v___y_2268_; uint8_t v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; uint8_t v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; uint8_t v___y_2289_; uint8_t v___y_2290_; lean_object* v___y_2291_; uint8_t v___y_2295_; uint8_t v___y_2296_; uint8_t v___x_2306_; uint8_t v___y_2308_; uint8_t v___x_2314_; 
v___x_2306_ = 2;
v___x_2314_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2221_, v___x_2306_);
if (v___x_2314_ == 0)
{
v___y_2308_ = v___x_2314_;
goto v___jp_2307_;
}
else
{
uint8_t v___x_2315_; 
lean_inc_ref(v_msgData_2220_);
v___x_2315_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2220_);
if (v___x_2315_ == 0)
{
v___y_2308_ = v___x_2315_;
goto v___jp_2307_;
}
else
{
lean_object* v___x_2316_; uint8_t v_tag_2317_; 
lean_dec_ref(v_msgData_2220_);
v___x_2316_ = lean_box(0);
v_tag_2317_ = 0;
struct lean_results_1 _res = {v___x_2316_, v_tag_2317_};
return _res;
}
}
v___jp_2226_:
{
lean_object* v_currNamespace_2236_; lean_object* v_openDecls_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v_env_2242_; lean_object* v_nextMacroScope_2243_; lean_object* v_ngen_2244_; lean_object* v_auxDeclNGen_2245_; lean_object* v_traceState_2246_; lean_object* v_cache_2247_; lean_object* v_recordedDeps_2248_; lean_object* v_messages_2249_; lean_object* v_infoState_2250_; lean_object* v_snapshotTasks_2251_; lean_object* v___x_2253_; uint8_t v_isShared_2254_; uint8_t v_isSharedCheck_2262_; 
v_currNamespace_2236_ = lean_ctor_get(v_toCold_2234_, 4);
v_openDecls_2237_ = lean_ctor_get(v_toCold_2234_, 5);
lean_inc(v_openDecls_2237_);
lean_inc(v_currNamespace_2236_);
v___x_2238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2238_, 0, v_currNamespace_2236_);
lean_ctor_set(v___x_2238_, 1, v_openDecls_2237_);
v___x_2239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2238_);
lean_ctor_set(v___x_2239_, 1, v___y_2232_);
lean_inc_ref(v___y_2233_);
lean_inc_ref(v___y_2229_);
v___x_2240_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2240_, 0, v___y_2229_);
lean_ctor_set(v___x_2240_, 1, v___y_2228_);
lean_ctor_set(v___x_2240_, 2, v___y_2227_);
lean_ctor_set(v___x_2240_, 3, v___y_2233_);
lean_ctor_set(v___x_2240_, 4, v___x_2239_);
lean_ctor_set_uint8(v___x_2240_, sizeof(void*)*5, v___y_2230_);
lean_ctor_set_uint8(v___x_2240_, sizeof(void*)*5 + 1, v___y_2231_);
lean_ctor_set_uint8(v___x_2240_, sizeof(void*)*5 + 2, v_isSilent_2222_);
v___x_2241_ = lean_st_ref_take(v___y_2235_);
v_env_2242_ = lean_ctor_get(v___x_2241_, 0);
v_nextMacroScope_2243_ = lean_ctor_get(v___x_2241_, 1);
v_ngen_2244_ = lean_ctor_get(v___x_2241_, 2);
v_auxDeclNGen_2245_ = lean_ctor_get(v___x_2241_, 3);
v_traceState_2246_ = lean_ctor_get(v___x_2241_, 4);
v_cache_2247_ = lean_ctor_get(v___x_2241_, 5);
v_recordedDeps_2248_ = lean_ctor_get(v___x_2241_, 6);
v_messages_2249_ = lean_ctor_get(v___x_2241_, 7);
v_infoState_2250_ = lean_ctor_get(v___x_2241_, 8);
v_snapshotTasks_2251_ = lean_ctor_get(v___x_2241_, 9);
v_isSharedCheck_2262_ = !lean_is_exclusive(v___x_2241_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2253_ = v___x_2241_;
v_isShared_2254_ = v_isSharedCheck_2262_;
goto v_resetjp_2252_;
}
else
{
lean_inc(v_snapshotTasks_2251_);
lean_inc(v_infoState_2250_);
lean_inc(v_messages_2249_);
lean_inc(v_recordedDeps_2248_);
lean_inc(v_cache_2247_);
lean_inc(v_traceState_2246_);
lean_inc(v_auxDeclNGen_2245_);
lean_inc(v_ngen_2244_);
lean_inc(v_nextMacroScope_2243_);
lean_inc(v_env_2242_);
lean_dec(v___x_2241_);
v___x_2253_ = lean_box(0);
v_isShared_2254_ = v_isSharedCheck_2262_;
goto v_resetjp_2252_;
}
v_resetjp_2252_:
{
lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2258_; 
v___x_2255_ = lean_box(0);
v___x_2256_ = l_Lean_MessageLog_add(v___x_2240_, v_messages_2249_);
if (v_isShared_2254_ == 0)
{
lean_ctor_set(v___x_2253_, 7, v___x_2256_);
v___x_2258_ = v___x_2253_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v_env_2242_);
lean_ctor_set(v_reuseFailAlloc_2261_, 1, v_nextMacroScope_2243_);
lean_ctor_set(v_reuseFailAlloc_2261_, 2, v_ngen_2244_);
lean_ctor_set(v_reuseFailAlloc_2261_, 3, v_auxDeclNGen_2245_);
lean_ctor_set(v_reuseFailAlloc_2261_, 4, v_traceState_2246_);
lean_ctor_set(v_reuseFailAlloc_2261_, 5, v_cache_2247_);
lean_ctor_set(v_reuseFailAlloc_2261_, 6, v_recordedDeps_2248_);
lean_ctor_set(v_reuseFailAlloc_2261_, 7, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2261_, 8, v_infoState_2250_);
lean_ctor_set(v_reuseFailAlloc_2261_, 9, v_snapshotTasks_2251_);
v___x_2258_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
lean_object* v___x_2259_; uint8_t v_tag_2260_; 
v___x_2259_ = lean_st_ref_put(v___y_2235_, v___x_2258_);
v_tag_2260_ = 0;
struct lean_results_1 _res = {v___x_2255_, v_tag_2260_};
return _res;
}
}
}
v___jp_2263_:
{
lean_object* v_fileName_2272_; lean_object* v_fileMap_2273_; lean_object* v___x_2274_; lean_object* v___y_2275_; uint8_t v___y_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; 
v_fileName_2272_ = lean_ctor_get(v___y_2270_, 0);
v_fileMap_2273_ = lean_ctor_get(v___y_2270_, 1);
v___x_2274_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2220_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v___x_2274_, v___y_2223_, v___y_2224_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_2273_, 2);
v___x_2277_ = l_Lean_FileMap_toPosition(v_fileMap_2273_, v___y_2267_);
lean_dec(v___y_2267_);
v___x_2278_ = l_Lean_FileMap_toPosition(v_fileMap_2273_, v___y_2271_);
lean_dec(v___y_2271_);
v___x_2279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2278_);
v___x_2280_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0));
if (v___y_2266_ == 0)
{
lean_dec_ref(v___y_2264_);
v___y_2227_ = v___x_2279_;
v___y_2228_ = v___x_2277_;
v___y_2229_ = v_fileName_2272_;
v___y_2230_ = v___y_2268_;
v___y_2231_ = v___y_2269_;
v___y_2232_ = v___y_2275_;
v___y_2233_ = v___x_2280_;
v_toCold_2234_ = v___y_2265_;
v___y_2235_ = v___y_2224_;
goto v___jp_2226_;
}
else
{
uint8_t v___x_2281_; 
lean_inc(v___y_2275_);
v___x_2281_ = l_Lean_MessageData_hasTag(v___y_2264_, v___y_2275_);
if (v___x_2281_ == 0)
{
lean_object* v___x_2282_; uint8_t v_tag_2283_; 
lean_dec_ref_known(v___x_2279_, 1);
lean_dec_ref(v___x_2277_);
lean_dec(v___y_2275_);
v___x_2282_ = lean_box(0);
v_tag_2283_ = 0;
struct lean_results_1 _res = {v___x_2282_, v_tag_2283_};
return _res;
}
else
{
v___y_2227_ = v___x_2279_;
v___y_2228_ = v___x_2277_;
v___y_2229_ = v_fileName_2272_;
v___y_2230_ = v___y_2268_;
v___y_2231_ = v___y_2269_;
v___y_2232_ = v___y_2275_;
v___y_2233_ = v___x_2280_;
v_toCold_2234_ = v___y_2265_;
v___y_2235_ = v___y_2224_;
goto v___jp_2226_;
}
}
}
v___jp_2284_:
{
lean_object* v___x_2292_; 
v___x_2292_ = l_Lean_Syntax_getTailPos_x3f(v___y_2288_, v___y_2289_);
lean_dec(v___y_2288_);
if (!lean_is_scalar(v___x_2292_))
{
lean_object* v_val_2293_; 
v_val_2293_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_val_2293_);
lean_dec_ref_known(v___x_2292_, 1);
v___y_2264_ = v___y_2286_;
v___y_2265_ = v___y_2287_;
v___y_2266_ = v___y_2285_;
v___y_2267_ = v___y_2291_;
v___y_2268_ = v___y_2289_;
v___y_2269_ = v___y_2290_;
v___y_2270_ = v___y_2287_;
v___y_2271_ = v_val_2293_;
goto v___jp_2263_;
}
else
{
lean_inc(v___y_2291_);
v___y_2264_ = v___y_2286_;
v___y_2265_ = v___y_2287_;
v___y_2266_ = v___y_2285_;
v___y_2267_ = v___y_2291_;
v___y_2268_ = v___y_2289_;
v___y_2269_ = v___y_2290_;
v___y_2270_ = v___y_2287_;
v___y_2271_ = v___y_2291_;
goto v___jp_2263_;
}
}
v___jp_2294_:
{
lean_object* v_toCold_2297_; lean_object* v_ref_2298_; uint8_t v_suppressElabErrors_2299_; lean_object* v___x_2300_; lean_object* v___f_2301_; lean_object* v_ref_2302_; lean_object* v___x_2303_; 
v_toCold_2297_ = lean_ctor_get(v___y_2223_, 0);
v_ref_2298_ = lean_ctor_get(v___y_2223_, 2);
v_suppressElabErrors_2299_ = lean_ctor_get_uint8(v___y_2223_, sizeof(void*)*3 + 2);
v___x_2300_ = lean_box(v_suppressElabErrors_2299_);
v___f_2301_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2301_, 0, v___x_2300_);
v_ref_2302_ = l_Lean_replaceRef(v_ref_2219_, v_ref_2298_);
v___x_2303_ = l_Lean_Syntax_getPos_x3f(v_ref_2302_, v___y_2295_);
if (!lean_is_scalar(v___x_2303_))
{
lean_object* v_val_2305_; 
v_val_2305_ = lean_ctor_get(v___x_2303_, 0);
lean_inc(v_val_2305_);
lean_dec_ref_known(v___x_2303_, 1);
v___y_2285_ = v_suppressElabErrors_2299_;
v___y_2286_ = v___f_2301_;
v___y_2287_ = v_toCold_2297_;
v___y_2288_ = v_ref_2302_;
v___y_2289_ = v___y_2295_;
v___y_2290_ = v___y_2296_;
v___y_2291_ = v_val_2305_;
goto v___jp_2284_;
}
else
{
lean_object* v___x_2304_; 
v___x_2304_ = lean_unsigned_to_nat(0u);
v___y_2285_ = v_suppressElabErrors_2299_;
v___y_2286_ = v___f_2301_;
v___y_2287_ = v_toCold_2297_;
v___y_2288_ = v_ref_2302_;
v___y_2289_ = v___y_2295_;
v___y_2290_ = v___y_2296_;
v___y_2291_ = v___x_2304_;
goto v___jp_2284_;
}
}
v___jp_2307_:
{
uint8_t v___x_2309_; uint8_t v___x_2310_; 
v___x_2309_ = 1;
v___x_2310_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2221_, v___x_2309_);
if (v___x_2310_ == 0)
{
v___y_2295_ = v___y_2308_;
v___y_2296_ = v_severity_2221_;
goto v___jp_2294_;
}
else
{
lean_object* v___x_2311_; lean_object* v___x_2312_; uint8_t v___x_2313_; 
v___x_2311_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2223_);
v___x_2312_ = l_Lean_warningAsError;
v___x_2313_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v___x_2311_, v___x_2312_);
lean_dec_ref(v___x_2311_);
if (v___x_2313_ == 0)
{
v___y_2295_ = v___y_2308_;
v___y_2296_ = v_severity_2221_;
goto v___jp_2294_;
}
else
{
v___y_2295_ = v___y_2308_;
v___y_2296_ = v___x_2306_;
goto v___jp_2294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___boxed(lean_object* v_ref_2318_, lean_object* v_msgData_2319_, lean_object* v_severity_2320_, lean_object* v_isSilent_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_){
_start:
{
uint8_t v_severity_boxed_2325_; uint8_t v_isSilent_boxed_2326_; lean_object* v_res_2327_; 
v_severity_boxed_2325_ = lean_unbox(v_severity_2320_);
v_isSilent_boxed_2326_ = lean_unbox(v_isSilent_2321_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(v_ref_2318_, v_msgData_2319_, v_severity_boxed_2325_, v_isSilent_boxed_2326_, v___y_2322_, v___y_2323_);
v_res_2327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2327_, 0, _res.v0);
}
lean_dec(v___y_2323_);
lean_dec_ref(v___y_2322_);
lean_dec(v_ref_2318_);
return v_res_2327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(lean_object* v_ref_2328_, lean_object* v_msgData_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
uint8_t v___x_2333_; uint8_t v___x_2334_; 
v___x_2333_ = 1;
v___x_2334_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(v_ref_2328_, v_msgData_2329_, v___x_2333_, v___x_2334_, v___y_2330_, v___y_2331_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2___boxed(lean_object* v_ref_2337_, lean_object* v_msgData_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_){
_start:
{
lean_object* v_res_2342_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(v_ref_2337_, v_msgData_2338_, v___y_2339_, v___y_2340_);
v_res_2342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2342_, 0, _res.v0);
}
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
lean_dec(v_ref_2337_);
return v_res_2342_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1(void){
_start:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2344_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0));
v___x_2345_ = l_Lean_stringToMessageData(v___x_2344_);
return v___x_2345_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3(void){
_start:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; 
v___x_2347_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2));
v___x_2348_ = l_Lean_stringToMessageData(v___x_2347_);
return v___x_2348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(lean_object* v_linterOption_2349_, lean_object* v_stx_2350_, lean_object* v_msg_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_name_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2374_; 
v_name_2355_ = lean_ctor_get(v_linterOption_2349_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_linterOption_2349_);
if (v_isSharedCheck_2374_ == 0)
{
lean_object* v_unused_2375_; 
v_unused_2375_ = lean_ctor_get(v_linterOption_2349_, 1);
lean_dec(v_unused_2375_);
v___x_2357_ = v_linterOption_2349_;
v_isShared_2358_ = v_isSharedCheck_2374_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_name_2355_);
lean_dec(v_linterOption_2349_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2374_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2362_; 
v___x_2359_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1, &l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1);
lean_inc(v_name_2355_);
v___x_2360_ = l_Lean_MessageData_ofName(v_name_2355_);
if (v_isShared_2358_ == 0)
{
lean_ctor_set_tag(v___x_2357_, 8);
lean_ctor_set(v___x_2357_, 1, v___x_2360_);
lean_ctor_set(v___x_2357_, 0, v___x_2359_);
v___x_2362_ = v___x_2357_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2359_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v___x_2360_);
v___x_2362_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v_disable_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___y_2371_; uint8_t v___y_2372_; 
v___x_2363_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3, &l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3);
v___x_2364_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2362_);
lean_ctor_set(v___x_2364_, 1, v___x_2363_);
v_disable_2365_ = l_Lean_MessageData_note(v___x_2364_);
v___x_2366_ = l_Lean_Linter_linterMessageTag;
v___x_2367_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2367_, 0, v_msg_2351_);
lean_ctor_set(v___x_2367_, 1, v_disable_2365_);
v___x_2368_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2366_);
lean_ctor_set(v___x_2368_, 1, v___x_2367_);
v___x_2369_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2369_, 0, v_name_2355_);
lean_ctor_set(v___x_2369_, 1, v___x_2368_);
lean_inc(v_stx_2350_);
v___x_2370_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_2370_, 0, v_stx_2350_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(v_stx_2350_, v___x_2370_, v___y_2352_, v___y_2353_);
v___y_2371_ = _res.v0;
v___y_2372_ = _res.v1;
}
lean_dec(v_stx_2350_);
struct lean_results_1 _res = {v___y_2371_, v___y_2372_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___boxed(lean_object* v_linterOption_2376_, lean_object* v_stx_2377_, lean_object* v_msg_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v_res_2382_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v_linterOption_2376_, v_stx_2377_, v_msg_2378_, v___y_2379_, v___y_2380_);
v_res_2382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2382_, 0, _res.v0);
}
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2379_);
return v_res_2382_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1(void){
_start:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; 
v___x_2384_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__0));
v___x_2385_ = l_Lean_stringToMessageData(v___x_2384_);
return v___x_2385_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3(void){
_start:
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
v___x_2387_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__2));
v___x_2388_ = l_Lean_stringToMessageData(v___x_2387_);
return v___x_2388_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5(void){
_start:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2390_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__4));
v___x_2391_ = l_Lean_stringToMessageData(v___x_2390_);
return v___x_2391_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__7(void){
_start:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___x_2393_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__6));
v___x_2394_ = l_Lean_stringToMessageData(v___x_2393_);
return v___x_2394_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9(void){
_start:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2396_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__8));
v___x_2397_ = l_Lean_stringToMessageData(v___x_2396_);
return v___x_2397_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__11(void){
_start:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; 
v___x_2399_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__10));
v___x_2400_ = l_Lean_stringToMessageData(v___x_2399_);
return v___x_2400_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__13(void){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2402_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__12));
v___x_2403_ = l_Lean_stringToMessageData(v___x_2402_);
return v___x_2403_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__15(void){
_start:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2405_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__14));
v___x_2406_ = l_Lean_stringToMessageData(v___x_2405_);
return v___x_2406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkDeprecatedSyntax(lean_object* v_stx_2407_, lean_object* v_macroStack_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_){
_start:
{
lean_object* v___x_2412_; lean_object* v_env_2413_; lean_object* v___x_2414_; lean_object* v_toEnvExtension_2415_; lean_object* v_asyncMode_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v_state_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2569_; 
v___x_2412_ = lean_st_ref_get(v_a_2410_);
v_env_2413_ = lean_ctor_get(v___x_2412_, 0);
lean_inc_ref(v_env_2413_);
lean_dec(v___x_2412_);
v___x_2414_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_2415_ = lean_ctor_get(v___x_2414_, 0);
v_asyncMode_2416_ = lean_ctor_get(v_toEnvExtension_2415_, 2);
v___x_2417_ = lean_box(0);
v___x_2418_ = 0;
v___x_2419_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_2420_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2419_, v_toEnvExtension_2415_, v_env_2413_, v_asyncMode_2416_, v___x_2417_, v___x_2418_);
lean_dec_ref(v_env_2413_);
v_state_2421_ = lean_ctor_get(v___x_2420_, 1);
v_isSharedCheck_2569_ = !lean_is_exclusive(v___x_2420_);
if (v_isSharedCheck_2569_ == 0)
{
lean_object* v_unused_2570_; 
v_unused_2570_ = lean_ctor_get(v___x_2420_, 0);
lean_dec(v_unused_2570_);
v___x_2423_ = v___x_2420_;
v_isShared_2424_ = v_isSharedCheck_2569_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_state_2421_);
lean_dec(v___x_2420_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2569_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v_snd_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2567_; 
v_snd_2425_ = lean_ctor_get(v_state_2421_, 1);
v_isSharedCheck_2567_ = !lean_is_exclusive(v_state_2421_);
if (v_isSharedCheck_2567_ == 0)
{
lean_object* v_unused_2568_; 
v_unused_2568_ = lean_ctor_get(v_state_2421_, 0);
lean_dec(v_unused_2568_);
v___x_2427_ = v_state_2421_;
v_isShared_2428_ = v_isSharedCheck_2567_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_snd_2425_);
lean_dec(v_state_2421_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2567_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
lean_inc(v_stx_2407_);
v___x_2429_ = l_Lean_Syntax_getKind(v_stx_2407_);
v___x_2430_ = lean_thunk_get_own(v_snd_2425_);
lean_dec(v_snd_2425_);
v___x_2431_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2430_, v___x_2429_);
lean_dec(v___x_2430_);
if (lean_obj_tag(v___x_2431_) == 1)
{
lean_object* v_val_2432_; lean_object* v___y_2433_; uint8_t v___y_2434_; lean_object* v___x_2435_; uint8_t v___x_2436_; 
v_val_2432_ = lean_ctor_get(v___x_2431_, 0);
lean_inc(v_val_2432_);
lean_dec_ref_known(v___x_2431_, 1);
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v_a_2409_, v_a_2410_);
v___y_2433_ = _res.v0;
v___y_2434_ = _res.v1;
}
v___x_2435_ = l_Lean_Linter_linter_deprecated_syntax;
v___x_2436_ = l_Lean_Linter_getLinterValue(v___x_2435_, v___y_2433_);
lean_dec(v___y_2433_);
if (v___x_2436_ == 0)
{
lean_object* v___x_2437_; uint8_t v_tag_2438_; 
lean_dec(v_val_2432_);
lean_dec(v___x_2429_);
lean_del_object(v___x_2427_);
lean_del_object(v___x_2423_);
lean_dec(v_macroStack_2408_);
lean_dec(v_stx_2407_);
v___x_2437_ = lean_box(0);
v_tag_2438_ = 0;
struct lean_results_1 _res = {v___x_2437_, v_tag_2438_};
return _res;
}
else
{
lean_object* v___y_2439_; uint8_t v___y_2440_; 
{
struct lean_results_1 _res = l_Lean_Core_shouldCheckDeprecated___redArg(v_stx_2407_, v_a_2409_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
if (v___y_2440_ == 0)
{
uint8_t v___x_2441_; 
v___x_2441_ = lean_unbox(v___y_2439_);
lean_dec(v___y_2439_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; uint8_t v_tag_2443_; 
lean_dec(v_val_2432_);
lean_dec(v___x_2429_);
lean_del_object(v___x_2427_);
lean_del_object(v___x_2423_);
lean_dec(v_macroStack_2408_);
lean_dec(v_stx_2407_);
v___x_2442_ = lean_box(0);
v_tag_2443_ = 0;
struct lean_results_1 _res = {v___x_2442_, v_tag_2443_};
return _res;
}
else
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2444_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(v_val_2432_);
v___x_2445_ = l_Lean_Syntax_getHeadInfo(v_stx_2407_);
if (lean_obj_tag(v___x_2445_) == 0)
{
lean_object* v___y_2446_; uint8_t v___y_2447_; 
lean_dec_ref_known(v___x_2445_, 4);
lean_dec(v_macroStack_2408_);
lean_inc(v_stx_2407_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2407_, v_a_2409_, v_a_2410_);
v___y_2446_ = _res.v0;
v___y_2447_ = _res.v1;
}
if (v___y_2447_ == 0)
{
lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2451_; 
v___x_2448_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1);
v___x_2449_ = l_Lean_MessageData_ofName(v___x_2429_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set_tag(v___x_2427_, 8);
lean_ctor_set(v___x_2427_, 1, v___x_2449_);
lean_ctor_set(v___x_2427_, 0, v___x_2448_);
v___x_2451_ = v___x_2427_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v___x_2448_);
lean_ctor_set(v_reuseFailAlloc_2462_, 1, v___x_2449_);
v___x_2451_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2452_; lean_object* v___x_2454_; 
v___x_2452_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__3, &l_Lean_Elab_checkDeprecatedSyntax___closed__3_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3);
if (v_isShared_2424_ == 0)
{
lean_ctor_set_tag(v___x_2423_, 8);
lean_ctor_set(v___x_2423_, 1, v___x_2452_);
lean_ctor_set(v___x_2423_, 0, v___x_2451_);
v___x_2454_ = v___x_2423_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v___x_2451_);
lean_ctor_set(v_reuseFailAlloc_2461_, 1, v___x_2452_);
v___x_2454_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___y_2457_; uint8_t v___y_2458_; 
v___x_2455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2455_, 0, v___x_2454_);
lean_ctor_set(v___x_2455_, 1, v___x_2444_);
v___x_2456_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
lean_ctor_set(v___x_2456_, 1, v___y_2446_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2435_, v_stx_2407_, v___x_2456_, v_a_2409_, v_a_2410_);
v___y_2457_ = _res.v0;
v___y_2458_ = _res.v1;
}
if (v___y_2458_ == 0)
{
lean_object* v___x_2459_; uint8_t v_tag_2460_; 
lean_dec(v___y_2457_);
v___x_2459_ = lean_box(0);
v_tag_2460_ = 0;
struct lean_results_1 _res = {v___x_2459_, v_tag_2460_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2457_, v___y_2458_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2463_; 
lean_dec_ref(v___x_2444_);
lean_dec(v___x_2429_);
lean_del_object(v___x_2427_);
lean_del_object(v___x_2423_);
lean_dec(v_stx_2407_);
v_tag_2463_ = 1;
struct lean_results_1 _res = {v___y_2446_, v_tag_2463_};
return _res;
}
}
else
{
lean_dec(v___x_2445_);
if (!lean_is_scalar(v_macroStack_2408_))
{
lean_object* v_head_2476_; lean_object* v_tail_2477_; lean_object* v___x_2479_; uint8_t v_isShared_2480_; uint8_t v_isSharedCheck_2563_; 
lean_dec(v_stx_2407_);
v_head_2476_ = lean_ctor_get(v_macroStack_2408_, 0);
v_tail_2477_ = lean_ctor_get(v_macroStack_2408_, 1);
v_isSharedCheck_2563_ = !lean_is_exclusive(v_macroStack_2408_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2479_ = v_macroStack_2408_;
v_isShared_2480_ = v_isSharedCheck_2563_;
goto v_resetjp_2478_;
}
else
{
lean_inc(v_tail_2477_);
lean_inc(v_head_2476_);
lean_dec(v_macroStack_2408_);
v___x_2479_ = lean_box(0);
v_isShared_2480_ = v_isSharedCheck_2563_;
goto v_resetjp_2478_;
}
v_resetjp_2478_:
{
if (!lean_is_scalar(v_tail_2477_))
{
lean_object* v_head_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2561_; 
v_head_2508_ = lean_ctor_get(v_tail_2477_, 0);
v_isSharedCheck_2561_ = !lean_is_exclusive(v_tail_2477_);
if (v_isSharedCheck_2561_ == 0)
{
lean_object* v_unused_2562_; 
v_unused_2562_ = lean_ctor_get(v_tail_2477_, 1);
lean_dec(v_unused_2562_);
v___x_2510_ = v_tail_2477_;
v_isShared_2511_ = v_isSharedCheck_2561_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_head_2508_);
lean_dec(v_tail_2477_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2561_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v_before_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2559_; 
v_before_2512_ = lean_ctor_get(v_head_2476_, 0);
v_isSharedCheck_2559_ = !lean_is_exclusive(v_head_2476_);
if (v_isSharedCheck_2559_ == 0)
{
lean_object* v_unused_2560_; 
v_unused_2560_ = lean_ctor_get(v_head_2476_, 1);
lean_dec(v_unused_2560_);
v___x_2514_ = v_head_2476_;
v_isShared_2515_ = v_isSharedCheck_2559_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_before_2512_);
lean_dec(v_head_2476_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2559_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v_before_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2557_; 
v_before_2516_ = lean_ctor_get(v_head_2508_, 0);
v_isSharedCheck_2557_ = !lean_is_exclusive(v_head_2508_);
if (v_isSharedCheck_2557_ == 0)
{
lean_object* v_unused_2558_; 
v_unused_2558_ = lean_ctor_get(v_head_2508_, 1);
lean_dec(v_unused_2558_);
v___x_2518_ = v_head_2508_;
v_isShared_2519_ = v_isSharedCheck_2557_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_before_2516_);
lean_dec(v_head_2508_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2557_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___y_2523_; uint8_t v___x_2550_; 
v___x_2520_ = l_Lean_Syntax_getKind(v_before_2516_);
lean_inc(v_before_2512_);
v___x_2521_ = l_Lean_Syntax_getKind(v_before_2512_);
v___x_2550_ = lean_name_eq(v___x_2520_, v___x_2521_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2551_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__13, &l_Lean_Elab_checkDeprecatedSyntax___closed__13_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__13);
v___x_2552_ = l_Lean_MessageData_ofName(v___x_2520_);
v___x_2553_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2553_, 0, v___x_2551_);
lean_ctor_set(v___x_2553_, 1, v___x_2552_);
v___x_2554_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__15, &l_Lean_Elab_checkDeprecatedSyntax___closed__15_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__15);
v___x_2555_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2553_);
lean_ctor_set(v___x_2555_, 1, v___x_2554_);
v___y_2523_ = v___x_2555_;
goto v___jp_2522_;
}
else
{
lean_object* v___x_2556_; 
lean_dec(v___x_2520_);
v___x_2556_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
v___y_2523_ = v___x_2556_;
goto v___jp_2522_;
}
v___jp_2522_:
{
lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2527_; 
v___x_2524_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__5, &l_Lean_Elab_checkDeprecatedSyntax___closed__5_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5);
v___x_2525_ = l_Lean_MessageData_ofName(v___x_2521_);
if (v_isShared_2519_ == 0)
{
lean_ctor_set_tag(v___x_2518_, 8);
lean_ctor_set(v___x_2518_, 1, v___x_2525_);
lean_ctor_set(v___x_2518_, 0, v___x_2524_);
v___x_2527_ = v___x_2518_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v___x_2524_);
lean_ctor_set(v_reuseFailAlloc_2549_, 1, v___x_2525_);
v___x_2527_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
lean_object* v___x_2528_; lean_object* v___x_2530_; 
v___x_2528_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2511_ == 0)
{
lean_ctor_set_tag(v___x_2510_, 8);
lean_ctor_set(v___x_2510_, 1, v___x_2528_);
lean_ctor_set(v___x_2510_, 0, v___x_2527_);
v___x_2530_ = v___x_2510_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v___x_2527_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v___x_2528_);
v___x_2530_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
lean_object* v___x_2532_; 
if (v_isShared_2515_ == 0)
{
lean_ctor_set_tag(v___x_2514_, 8);
lean_ctor_set(v___x_2514_, 1, v___y_2523_);
lean_ctor_set(v___x_2514_, 0, v___x_2530_);
v___x_2532_ = v___x_2514_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v___x_2530_);
lean_ctor_set(v_reuseFailAlloc_2547_, 1, v___y_2523_);
v___x_2532_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___x_2533_; lean_object* v___x_2535_; 
v___x_2533_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__11, &l_Lean_Elab_checkDeprecatedSyntax___closed__11_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__11);
if (v_isShared_2480_ == 0)
{
lean_ctor_set_tag(v___x_2479_, 8);
lean_ctor_set(v___x_2479_, 1, v___x_2533_);
lean_ctor_set(v___x_2479_, 0, v___x_2532_);
v___x_2535_ = v___x_2479_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v___x_2532_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v___x_2533_);
v___x_2535_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
lean_object* v___x_2536_; lean_object* v___x_2538_; 
v___x_2536_ = l_Lean_MessageData_ofName(v___x_2429_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set_tag(v___x_2427_, 8);
lean_ctor_set(v___x_2427_, 1, v___x_2536_);
lean_ctor_set(v___x_2427_, 0, v___x_2535_);
v___x_2538_ = v___x_2427_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___x_2535_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v___x_2536_);
v___x_2538_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
lean_object* v___x_2540_; 
if (v_isShared_2424_ == 0)
{
lean_ctor_set_tag(v___x_2423_, 8);
lean_ctor_set(v___x_2423_, 1, v___x_2528_);
lean_ctor_set(v___x_2423_, 0, v___x_2538_);
v___x_2540_ = v___x_2423_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2544_, 1, v___x_2528_);
v___x_2540_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
lean_object* v___x_2541_; 
v___x_2541_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2540_);
lean_ctor_set(v___x_2541_, 1, v___x_2444_);
return l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2435_, v_before_2512_, v___x_2541_, v_a_2409_, v_a_2410_);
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
lean_object* v_before_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2506_; 
v_before_2481_ = lean_ctor_get(v_head_2476_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v_head_2476_);
if (v_isSharedCheck_2506_ == 0)
{
lean_object* v_unused_2507_; 
v_unused_2507_ = lean_ctor_get(v_head_2476_, 1);
lean_dec(v_unused_2507_);
v___x_2483_ = v_head_2476_;
v_isShared_2484_ = v_isSharedCheck_2506_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_before_2481_);
lean_dec(v_head_2476_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2506_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2489_; 
v___x_2485_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__5, &l_Lean_Elab_checkDeprecatedSyntax___closed__5_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5);
lean_inc(v_before_2481_);
v___x_2486_ = l_Lean_Syntax_getKind(v_before_2481_);
v___x_2487_ = l_Lean_MessageData_ofName(v___x_2486_);
if (v_isShared_2484_ == 0)
{
lean_ctor_set_tag(v___x_2483_, 8);
lean_ctor_set(v___x_2483_, 1, v___x_2487_);
lean_ctor_set(v___x_2483_, 0, v___x_2485_);
v___x_2489_ = v___x_2483_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2485_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v___x_2487_);
v___x_2489_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
lean_object* v___x_2490_; lean_object* v___x_2492_; 
v___x_2490_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__7, &l_Lean_Elab_checkDeprecatedSyntax___closed__7_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__7);
if (v_isShared_2480_ == 0)
{
lean_ctor_set_tag(v___x_2479_, 8);
lean_ctor_set(v___x_2479_, 1, v___x_2490_);
lean_ctor_set(v___x_2479_, 0, v___x_2489_);
v___x_2492_ = v___x_2479_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v___x_2489_);
lean_ctor_set(v_reuseFailAlloc_2504_, 1, v___x_2490_);
v___x_2492_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
lean_object* v___x_2493_; lean_object* v___x_2495_; 
v___x_2493_ = l_Lean_MessageData_ofName(v___x_2429_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set_tag(v___x_2427_, 8);
lean_ctor_set(v___x_2427_, 1, v___x_2493_);
lean_ctor_set(v___x_2427_, 0, v___x_2492_);
v___x_2495_ = v___x_2427_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v___x_2492_);
lean_ctor_set(v_reuseFailAlloc_2503_, 1, v___x_2493_);
v___x_2495_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
lean_object* v___x_2496_; lean_object* v___x_2498_; 
v___x_2496_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2424_ == 0)
{
lean_ctor_set_tag(v___x_2423_, 8);
lean_ctor_set(v___x_2423_, 1, v___x_2496_);
lean_ctor_set(v___x_2423_, 0, v___x_2495_);
v___x_2498_ = v___x_2423_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v___x_2495_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v___x_2496_);
v___x_2498_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
lean_object* v___x_2499_; 
v___x_2499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2499_, 0, v___x_2498_);
lean_ctor_set(v___x_2499_, 1, v___x_2444_);
return l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2435_, v_before_2481_, v___x_2499_, v_a_2409_, v_a_2410_);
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
lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2467_; 
v___x_2464_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1);
v___x_2465_ = l_Lean_MessageData_ofName(v___x_2429_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set_tag(v___x_2427_, 8);
lean_ctor_set(v___x_2427_, 1, v___x_2465_);
lean_ctor_set(v___x_2427_, 0, v___x_2464_);
v___x_2467_ = v___x_2427_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v___x_2464_);
lean_ctor_set(v_reuseFailAlloc_2475_, 1, v___x_2465_);
v___x_2467_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
lean_object* v___x_2468_; lean_object* v___x_2470_; 
v___x_2468_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__3, &l_Lean_Elab_checkDeprecatedSyntax___closed__3_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3);
if (v_isShared_2424_ == 0)
{
lean_ctor_set_tag(v___x_2423_, 8);
lean_ctor_set(v___x_2423_, 1, v___x_2468_);
lean_ctor_set(v___x_2423_, 0, v___x_2467_);
v___x_2470_ = v___x_2423_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2467_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2468_);
v___x_2470_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
lean_object* v___x_2471_; 
v___x_2471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2470_);
lean_ctor_set(v___x_2471_, 1, v___x_2444_);
return l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2435_, v_stx_2407_, v___x_2471_, v_a_2409_, v_a_2410_);
}
}
}
}
}
}
else
{
uint8_t v_tag_2564_; 
lean_dec(v_val_2432_);
lean_dec(v___x_2429_);
lean_del_object(v___x_2427_);
lean_del_object(v___x_2423_);
lean_dec(v_macroStack_2408_);
lean_dec(v_stx_2407_);
v_tag_2564_ = 1;
struct lean_results_1 _res = {v___y_2439_, v_tag_2564_};
return _res;
}
}
}
else
{
lean_object* v___x_2565_; uint8_t v_tag_2566_; 
lean_dec(v___x_2431_);
lean_dec(v___x_2429_);
lean_del_object(v___x_2427_);
lean_del_object(v___x_2423_);
lean_dec(v_macroStack_2408_);
lean_dec(v_stx_2407_);
v___x_2565_ = lean_box(0);
v_tag_2566_ = 0;
struct lean_results_1 _res = {v___x_2565_, v_tag_2566_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax___boxed(lean_object* v_stx_2571_, lean_object* v_macroStack_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
lean_object* v_res_2576_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkDeprecatedSyntax(v_stx_2571_, v_macroStack_2572_, v_a_2573_, v_a_2574_);
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
lean_dec(v_a_2574_);
lean_dec_ref(v_a_2573_);
return v_res_2576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(lean_object* v_o_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v_o_2577_, v___y_2579_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___boxed(lean_object* v_o_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_){
_start:
{
lean_object* v_res_2587_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(v_o_2583_, v___y_2584_, v___y_2585_);
v_res_2587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2587_, 0, _res.v0);
}
lean_dec(v___y_2585_);
lean_dec_ref(v___y_2584_);
return v_res_2587_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1(void){
_start:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0));
v___x_2590_ = l_Lean_stringToMessageData(v___x_2589_);
return v___x_2590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_checkDeprecatedQuotedSyntax(lean_object* v_stx_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_){
_start:
{
lean_object* v___x_2595_; lean_object* v_env_2596_; lean_object* v___x_2597_; lean_object* v_toEnvExtension_2598_; lean_object* v_asyncMode_2599_; lean_object* v___x_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v_state_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2652_; 
v___x_2595_ = lean_st_ref_get(v_a_2593_);
v_env_2596_ = lean_ctor_get(v___x_2595_, 0);
lean_inc_ref(v_env_2596_);
lean_dec(v___x_2595_);
v___x_2597_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_2598_ = lean_ctor_get(v___x_2597_, 0);
v_asyncMode_2599_ = lean_ctor_get(v_toEnvExtension_2598_, 2);
v___x_2600_ = lean_box(0);
v___x_2601_ = 0;
v___x_2602_ = lean_obj_once(&l_Lean_Elab_isDeprecatedSyntax___closed__2, &l_Lean_Elab_isDeprecatedSyntax___closed__2_once, _init_l_Lean_Elab_isDeprecatedSyntax___closed__2);
v___x_2603_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2602_, v_toEnvExtension_2598_, v_env_2596_, v_asyncMode_2599_, v___x_2600_, v___x_2601_);
lean_dec_ref(v_env_2596_);
v_state_2604_ = lean_ctor_get(v___x_2603_, 1);
v_isSharedCheck_2652_ = !lean_is_exclusive(v___x_2603_);
if (v_isSharedCheck_2652_ == 0)
{
lean_object* v_unused_2653_; 
v_unused_2653_ = lean_ctor_get(v___x_2603_, 0);
lean_dec(v_unused_2653_);
v___x_2606_ = v___x_2603_;
v_isShared_2607_ = v_isSharedCheck_2652_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_state_2604_);
lean_dec(v___x_2603_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2652_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v_snd_2608_; lean_object* v___x_2610_; uint8_t v_isShared_2611_; uint8_t v_isSharedCheck_2650_; 
v_snd_2608_ = lean_ctor_get(v_state_2604_, 1);
v_isSharedCheck_2650_ = !lean_is_exclusive(v_state_2604_);
if (v_isSharedCheck_2650_ == 0)
{
lean_object* v_unused_2651_; 
v_unused_2651_ = lean_ctor_get(v_state_2604_, 0);
lean_dec(v_unused_2651_);
v___x_2610_ = v_state_2604_;
v_isShared_2611_ = v_isSharedCheck_2650_;
goto v_resetjp_2609_;
}
else
{
lean_inc(v_snd_2608_);
lean_dec(v_state_2604_);
v___x_2610_ = lean_box(0);
v_isShared_2611_ = v_isSharedCheck_2650_;
goto v_resetjp_2609_;
}
v_resetjp_2609_:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2612_ = lean_thunk_get_own(v_snd_2608_);
lean_dec(v_snd_2608_);
lean_inc(v_stx_2591_);
v___x_2613_ = l_Lean_Syntax_getKind(v_stx_2591_);
v___x_2614_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2612_, v___x_2613_);
lean_dec(v___x_2612_);
if (lean_obj_tag(v___x_2614_) == 1)
{
lean_object* v_val_2615_; lean_object* v___x_2616_; 
v_val_2615_ = lean_ctor_get(v___x_2614_, 0);
lean_inc(v_val_2615_);
lean_dec_ref_known(v___x_2614_, 1);
v___x_2616_ = l_Lean_Syntax_getHeadInfo(v_stx_2591_);
if (lean_obj_tag(v___x_2616_) == 1)
{
lean_object* v___x_2617_; uint8_t v_tag_2618_; 
lean_dec_ref_known(v___x_2616_, 2);
lean_dec(v_val_2615_);
lean_dec(v___x_2613_);
lean_del_object(v___x_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_stx_2591_);
v___x_2617_ = lean_box(0);
v_tag_2618_ = 0;
struct lean_results_1 _res = {v___x_2617_, v_tag_2618_};
return _res;
}
else
{
lean_object* v___y_2619_; uint8_t v___y_2620_; lean_object* v___x_2621_; uint8_t v___x_2622_; 
lean_dec(v___x_2616_);
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v_a_2592_, v_a_2593_);
v___y_2619_ = _res.v0;
v___y_2620_ = _res.v1;
}
v___x_2621_ = l_Lean_Linter_linter_deprecated_syntax;
v___x_2622_ = l_Lean_Linter_getLinterValue(v___x_2621_, v___y_2619_);
lean_dec(v___y_2619_);
if (v___x_2622_ == 0)
{
lean_object* v___x_2623_; uint8_t v_tag_2624_; 
lean_dec(v_val_2615_);
lean_dec(v___x_2613_);
lean_del_object(v___x_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_stx_2591_);
v___x_2623_ = lean_box(0);
v_tag_2624_ = 0;
struct lean_results_1 _res = {v___x_2623_, v_tag_2624_};
return _res;
}
else
{
lean_object* v___y_2625_; uint8_t v___y_2626_; 
{
struct lean_results_1 _res = l_Lean_Core_shouldCheckDeprecated___redArg(v_stx_2591_, v_a_2592_);
v___y_2625_ = _res.v0;
v___y_2626_ = _res.v1;
}
if (v___y_2626_ == 0)
{
uint8_t v___x_2627_; 
v___x_2627_ = lean_unbox(v___y_2625_);
lean_dec(v___y_2625_);
if (v___x_2627_ == 0)
{
lean_object* v___x_2628_; uint8_t v_tag_2629_; 
lean_dec(v_val_2615_);
lean_dec(v___x_2613_);
lean_del_object(v___x_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_stx_2591_);
v___x_2628_ = lean_box(0);
v_tag_2629_ = 0;
struct lean_results_1 _res = {v___x_2628_, v_tag_2629_};
return _res;
}
else
{
lean_object* v___y_2630_; uint8_t v___y_2631_; 
lean_inc(v_stx_2591_);
{
struct lean_results_1 _res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2591_, v_a_2592_, v_a_2593_);
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
if (v___y_2631_ == 0)
{
lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2635_; 
v___x_2632_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1);
v___x_2633_ = l_Lean_MessageData_ofName(v___x_2613_);
if (v_isShared_2611_ == 0)
{
lean_ctor_set_tag(v___x_2610_, 8);
lean_ctor_set(v___x_2610_, 1, v___x_2633_);
lean_ctor_set(v___x_2610_, 0, v___x_2632_);
v___x_2635_ = v___x_2610_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2632_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v___x_2633_);
v___x_2635_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
lean_object* v___x_2636_; lean_object* v___x_2638_; 
v___x_2636_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2607_ == 0)
{
lean_ctor_set_tag(v___x_2606_, 8);
lean_ctor_set(v___x_2606_, 1, v___x_2636_);
lean_ctor_set(v___x_2606_, 0, v___x_2635_);
v___x_2638_ = v___x_2606_;
goto v_reusejp_2637_;
}
else
{
lean_object* v_reuseFailAlloc_2644_; 
v_reuseFailAlloc_2644_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2644_, 0, v___x_2635_);
lean_ctor_set(v_reuseFailAlloc_2644_, 1, v___x_2636_);
v___x_2638_ = v_reuseFailAlloc_2644_;
goto v_reusejp_2637_;
}
v_reusejp_2637_:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
v___x_2639_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(v_val_2615_);
v___x_2640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2638_);
lean_ctor_set(v___x_2640_, 1, v___x_2639_);
v___x_2641_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2641_, 0, v___x_2640_);
lean_ctor_set(v___x_2641_, 1, v___y_2630_);
return l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2621_, v_stx_2591_, v___x_2641_, v_a_2592_, v_a_2593_);
}
}
}
else
{
uint8_t v_tag_2646_; 
lean_dec(v_val_2615_);
lean_dec(v___x_2613_);
lean_del_object(v___x_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_stx_2591_);
v_tag_2646_ = 1;
struct lean_results_1 _res = {v___y_2630_, v_tag_2646_};
return _res;
}
}
}
else
{
uint8_t v_tag_2647_; 
lean_dec(v_val_2615_);
lean_dec(v___x_2613_);
lean_del_object(v___x_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_stx_2591_);
v_tag_2647_ = 1;
struct lean_results_1 _res = {v___y_2625_, v_tag_2647_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2648_; uint8_t v_tag_2649_; 
lean_dec(v___x_2614_);
lean_dec(v___x_2613_);
lean_del_object(v___x_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_stx_2591_);
v___x_2648_ = lean_box(0);
v_tag_2649_ = 0;
struct lean_results_1 _res = {v___x_2648_, v_tag_2649_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___boxed(lean_object* v_stx_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_){
_start:
{
lean_object* v_res_2658_; 
{
struct lean_results_1 _res = l_Lean_Elab_checkDeprecatedQuotedSyntax(v_stx_2654_, v_a_2655_, v_a_2656_);
v_res_2658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2658_, 0, _res.v0);
}
lean_dec(v_a_2656_);
lean_dec_ref(v_a_2655_);
return v_res_2658_;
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
res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Linter_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_3204438947____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated_syntax = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated_syntax);
lean_dec_ref(res);
res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_deprecatedSyntaxExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_deprecatedSyntaxExt);
lean_dec_ref(res);
res = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedSyntax_Basic_1994602318____hygCtx___hyg_2____boxed(lean_box(0));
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
