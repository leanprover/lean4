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
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
extern lean_object* l_Lean_Linter_linterSetsExt;
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Std_HashMap_instInhabited___redArg();
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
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
LEAN_EXPORT uint8_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed(lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__3_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18_value;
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
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1_value;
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
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "syntax '"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__0 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__0_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__1;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "' has been deprecated"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__2 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__2_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__3;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "macro '"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__4 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__4_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__5;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "' produces deprecated syntax '"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__6 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__6_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__7;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__8 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__8_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__9;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " produces deprecated syntax '"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__10 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__10_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__11;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " (expanded from '"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__12 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__12_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__13;
static const lean_string_object l_Lean_Elab_checkDeprecatedSyntax___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "')"};
static const lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__14 = (const lean_object*)&l_Lean_Elab_checkDeprecatedSyntax___closed__14_value;
static lean_once_cell_t l_Lean_Elab_checkDeprecatedSyntax___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_checkDeprecatedSyntax___closed__15;
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "quotation uses deprecated syntax '"};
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
LEAN_EXPORT uint8_t l_Lean_Elab_isDeprecatedSyntax(lean_object* v_env_902_, lean_object* v_kind_903_){
_start:
{
lean_object* v___x_904_; lean_object* v_toEnvExtension_905_; lean_object* v_asyncMode_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v___x_904_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_905_ = lean_ctor_get(v___x_904_, 0);
v_asyncMode_906_ = lean_ctor_get(v_toEnvExtension_905_, 2);
v___x_907_ = lean_box(1);
v___x_908_ = lean_box(0);
v___x_909_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_907_, v___x_904_, v_env_902_, v_asyncMode_906_, v___x_908_);
v___x_910_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_kind_903_, v___x_909_);
lean_dec(v___x_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isDeprecatedSyntax___boxed(lean_object* v_env_911_, lean_object* v_kind_912_){
_start:
{
uint8_t v_res_913_; lean_object* v_r_914_; 
v_res_913_ = l_Lean_Elab_isDeprecatedSyntax(v_env_911_, v_kind_912_);
lean_dec(v_kind_912_);
v_r_914_ = lean_box(v_res_913_);
return v_r_914_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_915_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
return v___x_917_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_918_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_919_ = lean_unsigned_to_nat(0u);
v___x_920_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
lean_ctor_set(v___x_920_, 1, v___x_919_);
lean_ctor_set(v___x_920_, 2, v___x_919_);
lean_ctor_set(v___x_920_, 3, v___x_919_);
lean_ctor_set(v___x_920_, 4, v___x_918_);
lean_ctor_set(v___x_920_, 5, v___x_918_);
lean_ctor_set(v___x_920_, 6, v___x_918_);
lean_ctor_set(v___x_920_, 7, v___x_918_);
lean_ctor_set(v___x_920_, 8, v___x_918_);
lean_ctor_set(v___x_920_, 9, v___x_918_);
lean_ctor_set(v___x_920_, 10, v___x_918_);
return v___x_920_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_921_ = lean_unsigned_to_nat(32u);
v___x_922_ = lean_mk_empty_array_with_capacity(v___x_921_);
v___x_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
return v___x_923_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4(void){
_start:
{
size_t v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_924_ = ((size_t)5ULL);
v___x_925_ = lean_unsigned_to_nat(0u);
v___x_926_ = lean_unsigned_to_nat(32u);
v___x_927_ = lean_mk_empty_array_with_capacity(v___x_926_);
v___x_928_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__3);
v___x_929_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_929_, 0, v___x_928_);
lean_ctor_set(v___x_929_, 1, v___x_927_);
lean_ctor_set(v___x_929_, 2, v___x_925_);
lean_ctor_set(v___x_929_, 3, v___x_925_);
lean_ctor_set_usize(v___x_929_, 4, v___x_924_);
return v___x_929_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_930_ = lean_box(1);
v___x_931_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_932_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_933_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v___x_931_);
lean_ctor_set(v___x_933_, 2, v___x_930_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v___x_938_; lean_object* v_toCold_939_; lean_object* v_env_940_; lean_object* v_options_941_; uint8_t v___x_942_; lean_object* v_env_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_938_ = lean_st_ref_get(v___y_936_);
v_toCold_939_ = lean_ctor_get(v___y_935_, 0);
v_env_940_ = lean_ctor_get(v___x_938_, 0);
lean_inc_ref(v_env_940_);
lean_dec(v___x_938_);
v_options_941_ = lean_ctor_get(v_toCold_939_, 2);
v___x_942_ = 0;
v_env_943_ = l_Lean_Environment_setRecordingDeps(v_env_940_, v___x_942_);
v___x_944_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__2);
v___x_945_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__5);
lean_inc_ref(v_options_941_);
v___x_946_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_946_, 0, v_env_943_);
lean_ctor_set(v___x_946_, 1, v___x_944_);
lean_ctor_set(v___x_946_, 2, v___x_945_);
lean_ctor_set(v___x_946_, 3, v_options_941_);
v___x_947_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
lean_ctor_set(v___x_947_, 1, v_msgData_934_);
v___x_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_948_, 0, v___x_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msgData_949_, v___y_950_, v___y_951_);
lean_dec(v___y_951_);
lean_dec_ref(v___y_950_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v_ref_958_; lean_object* v___x_959_; lean_object* v_a_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_968_; 
v_ref_958_ = lean_ctor_get(v___y_955_, 2);
v___x_959_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_954_, v___y_955_, v___y_956_);
v_a_960_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_968_ == 0)
{
v___x_962_ = v___x_959_;
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_a_960_);
lean_dec(v___x_959_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; lean_object* v___x_966_; 
lean_inc(v_ref_958_);
v___x_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_964_, 0, v_ref_958_);
lean_ctor_set(v___x_964_, 1, v_a_960_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 1);
lean_ctor_set(v___x_962_, 0, v___x_964_);
v___x_966_ = v___x_962_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_964_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_969_, v___y_970_, v___y_971_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(lean_object* v_x_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
if (lean_obj_tag(v_x_974_) == 0)
{
lean_object* v_a_978_; lean_object* v___x_979_; lean_object* v___x_980_; 
v_a_978_ = lean_ctor_get(v_x_974_, 0);
lean_inc(v_a_978_);
lean_dec_ref_known(v_x_974_, 1);
v___x_979_ = l_Lean_stringToMessageData(v_a_978_);
v___x_980_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v___x_979_, v___y_975_, v___y_976_);
return v___x_980_;
}
else
{
lean_object* v_a_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_988_; 
v_a_981_ = lean_ctor_get(v_x_974_, 0);
v_isSharedCheck_988_ = !lean_is_exclusive(v_x_974_);
if (v_isSharedCheck_988_ == 0)
{
v___x_983_ = v_x_974_;
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_a_981_);
lean_dec(v_x_974_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
lean_ctor_set_tag(v___x_983_, 0);
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_a_981_);
v___x_986_ = v_reuseFailAlloc_987_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
return v___x_986_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg___boxed(lean_object* v_x_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v_x_989_, v___y_990_, v___y_991_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
return v_res_993_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(lean_object* v_opts_994_, lean_object* v_opt_995_){
_start:
{
lean_object* v_name_996_; lean_object* v_defValue_997_; lean_object* v_map_998_; lean_object* v___x_999_; 
v_name_996_ = lean_ctor_get(v_opt_995_, 0);
v_defValue_997_ = lean_ctor_get(v_opt_995_, 1);
v_map_998_ = lean_ctor_get(v_opts_994_, 0);
v___x_999_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_998_, v_name_996_);
if (lean_obj_tag(v___x_999_) == 0)
{
uint8_t v___x_1000_; 
v___x_1000_ = lean_unbox(v_defValue_997_);
return v___x_1000_;
}
else
{
lean_object* v_val_1001_; 
v_val_1001_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_val_1001_);
lean_dec_ref_known(v___x_999_, 1);
if (lean_obj_tag(v_val_1001_) == 1)
{
uint8_t v_v_1002_; 
v_v_1002_ = lean_ctor_get_uint8(v_val_1001_, 0);
lean_dec_ref_known(v_val_1001_, 0);
return v_v_1002_;
}
else
{
uint8_t v___x_1003_; 
lean_dec(v_val_1001_);
v___x_1003_ = lean_unbox(v_defValue_997_);
return v___x_1003_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_1004_, lean_object* v_opt_1005_){
_start:
{
uint8_t v_res_1006_; lean_object* v_r_1007_; 
v_res_1006_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v_opts_1004_, v_opt_1005_);
lean_dec_ref(v_opt_1005_);
lean_dec_ref(v_opts_1004_);
v_r_1007_ = lean_box(v_res_1006_);
return v_r_1007_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = lean_box(0);
v___x_1009_ = l_Lean_Elab_abortCommandExceptionId;
v___x_1010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v___x_1008_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg(){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___closed__0);
v___x_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v___y_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
return v_res_1015_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__0));
v___x_1018_ = l_Lean_stringToMessageData(v___x_1017_);
return v___x_1018_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1020_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__2));
v___x_1021_ = l_Lean_stringToMessageData(v___x_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(lean_object* v_constName_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1026_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1023_);
v___x_1027_ = l_Lean_meta_restrict;
v___x_1028_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v___x_1026_, v___x_1027_);
lean_dec_ref(v___x_1026_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; 
lean_dec(v_constName_1022_);
v___x_1029_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; uint8_t v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v_a_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1044_; 
v___x_1030_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__1);
v___x_1031_ = 0;
v___x_1032_ = l_Lean_MessageData_ofConstName(v_constName_1022_, v___x_1031_);
v___x_1033_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1030_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
v___x_1034_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___closed__3);
v___x_1035_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1033_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v___x_1036_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v___x_1035_, v___y_1023_, v___y_1024_);
v_a_1037_ = lean_ctor_get(v___x_1036_, 0);
v_isSharedCheck_1044_ = !lean_is_exclusive(v___x_1036_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1039_ = v___x_1036_;
v_isShared_1040_ = v_isSharedCheck_1044_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_a_1037_);
lean_dec(v___x_1036_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1044_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1042_; 
if (v_isShared_1040_ == 0)
{
v___x_1042_ = v___x_1039_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_a_1037_);
v___x_1042_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
return v___x_1042_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1045_, v___y_1046_, v___y_1047_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(lean_object* v_typeName_1050_, lean_object* v_constName_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v___x_1055_; lean_object* v_env_1056_; uint8_t v___x_1057_; 
v___x_1055_ = lean_st_ref_get(v___y_1053_);
v_env_1056_ = lean_ctor_get(v___x_1055_, 0);
lean_inc_ref(v_env_1056_);
lean_dec(v___x_1055_);
v___x_1057_ = lean_has_compile_error(v_env_1056_, v_constName_1051_);
lean_dec_ref(v_env_1056_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; lean_object* v_env_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1058_ = lean_st_ref_get(v___y_1053_);
v_env_1059_ = lean_ctor_get(v___x_1058_, 0);
lean_inc_ref(v_env_1059_);
lean_dec(v___x_1058_);
v___x_1060_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1052_);
v___x_1061_ = l_Lean_Environment_evalConstCheck___redArg(v_env_1059_, v___x_1060_, v_typeName_1050_, v_constName_1051_);
lean_dec_ref(v___x_1060_);
v___x_1062_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v___x_1061_, v___y_1052_, v___y_1053_);
return v___x_1062_;
}
else
{
lean_object* v___x_1063_; 
lean_inc(v_constName_1051_);
v___x_1063_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1051_, v___y_1052_, v___y_1053_);
if (lean_obj_tag(v___x_1063_) == 0)
{
lean_object* v___x_1064_; lean_object* v_env_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
lean_dec_ref_known(v___x_1063_, 1);
v___x_1064_ = lean_st_ref_get(v___y_1053_);
v_env_1065_ = lean_ctor_get(v___x_1064_, 0);
lean_inc_ref(v_env_1065_);
lean_dec(v___x_1064_);
v___x_1066_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1052_);
v___x_1067_ = l_Lean_Environment_evalConstCheck___redArg(v_env_1065_, v___x_1066_, v_typeName_1050_, v_constName_1051_);
lean_dec_ref(v___x_1066_);
v___x_1068_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v___x_1067_, v___y_1052_, v___y_1053_);
return v___x_1068_;
}
else
{
lean_object* v_a_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1076_; 
lean_dec(v_constName_1051_);
lean_dec(v_typeName_1050_);
v_a_1069_ = lean_ctor_get(v___x_1063_, 0);
v_isSharedCheck_1076_ = !lean_is_exclusive(v___x_1063_);
if (v_isSharedCheck_1076_ == 0)
{
v___x_1071_ = v___x_1063_;
v_isShared_1072_ = v_isSharedCheck_1076_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_a_1069_);
lean_dec(v___x_1063_);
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
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg___boxed(lean_object* v_typeName_1077_, lean_object* v_constName_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v_typeName_1077_, v_constName_1078_, v___y_1079_, v___y_1080_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(lean_object* v_declName_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___closed__1));
v___x_1092_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v___x_1091_, v_declName_1087_, v_a_1088_, v_a_1089_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe___boxed(lean_object* v_declName_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v_res_1097_; 
v_res_1097_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(v_declName_1093_, v_a_1094_, v_a_1095_);
lean_dec(v_a_1095_);
lean_dec_ref(v_a_1094_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(lean_object* v_00_u03b1_1098_, lean_object* v_typeName_1099_, lean_object* v_constName_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v___x_1104_; 
v___x_1104_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___redArg(v_typeName_1099_, v_constName_1100_, v___y_1101_, v___y_1102_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0___boxed(lean_object* v_00_u03b1_1105_, lean_object* v_typeName_1106_, lean_object* v_constName_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0(v_00_u03b1_1105_, v_typeName_1106_, v_constName_1107_, v___y_1108_, v___y_1109_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(lean_object* v_00_u03b1_1112_, lean_object* v_x_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___redArg(v_x_1113_, v___y_1114_, v___y_1115_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1118_, lean_object* v_x_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0(v_00_u03b1_1118_, v_x_1119_, v___y_1120_, v___y_1121_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___redArg();
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__4(v_00_u03b1_1129_, v___y_1130_, v___y_1131_);
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(lean_object* v_00_u03b1_1134_, lean_object* v_constName_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___redArg(v_constName_1135_, v___y_1136_, v___y_1137_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1140_, lean_object* v_constName_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v_res_1145_; 
v_res_1145_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1(v_00_u03b1_1140_, v_constName_1141_, v___y_1142_, v___y_1143_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1146_, lean_object* v_msg_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_1147_, v___y_1148_, v___y_1149_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1152_, lean_object* v_msg_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1(v_00_u03b1_1152_, v_msg_1153_, v___y_1154_, v___y_1155_);
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
return v_res_1157_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(uint8_t v___x_1158_, lean_object* v_s_1159_){
_start:
{
uint8_t v___x_1163_; 
v___x_1163_ = l_Lean_Syntax_isAtom(v_s_1159_);
if (v___x_1163_ == 0)
{
uint8_t v___x_1164_; 
v___x_1164_ = l_Lean_Syntax_isIdent(v_s_1159_);
if (v___x_1164_ == 0)
{
return v___x_1164_;
}
else
{
goto v___jp_1160_;
}
}
else
{
goto v___jp_1160_;
}
v___jp_1160_:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_Syntax_getHeadInfo(v_s_1159_);
if (lean_obj_tag(v___x_1161_) == 0)
{
uint8_t v___x_1162_; 
lean_dec_ref_known(v___x_1161_, 4);
v___x_1162_ = 0;
return v___x_1162_;
}
else
{
lean_dec(v___x_1161_);
return v___x_1158_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed(lean_object* v___x_1165_, lean_object* v_s_1166_){
_start:
{
uint8_t v___x_10046__boxed_1167_; uint8_t v_res_1168_; lean_object* v_r_1169_; 
v___x_10046__boxed_1167_ = lean_unbox(v___x_1165_);
v_res_1168_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0(v___x_10046__boxed_1167_, v_s_1166_);
lean_dec(v_s_1166_);
v_r_1169_ = lean_box(v_res_1168_);
return v_r_1169_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1170_ = lean_box(0);
v___x_1171_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
lean_ctor_set(v___x_1172_, 1, v___x_1170_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg(){
_start:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___closed__0);
v___x_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg___boxed(lean_object* v___y_1176_){
_start:
{
lean_object* v_res_1177_; 
v_res_1177_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
return v_res_1177_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(lean_object* v_env_1178_, lean_object* v_nm_1179_){
_start:
{
uint8_t v___x_1180_; uint8_t v___x_1181_; 
v___x_1180_ = 1;
v___x_1181_ = l_Lean_Environment_contains(v_env_1178_, v_nm_1179_, v___x_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0___boxed(lean_object* v_env_1182_, lean_object* v_nm_1183_){
_start:
{
uint8_t v_res_1184_; lean_object* v_r_1185_; 
v_res_1184_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1182_, v_nm_1183_);
v_r_1185_ = lean_box(v_res_1184_);
return v_r_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(lean_object* v_env_1186_, lean_object* v_declName_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
uint8_t v___x_1190_; lean_object* v_env_1191_; uint8_t v___x_1192_; 
v___x_1190_ = 0;
v_env_1191_ = l_Lean_Environment_setExporting(v_env_1186_, v___x_1190_);
lean_inc(v_declName_1187_);
lean_inc_ref(v_env_1191_);
v___x_1192_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1191_, v_declName_1187_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; uint8_t v___x_1194_; 
lean_inc(v_declName_1187_);
v___x_1193_ = l_Lean_mkPrivateName(v_env_1191_, v_declName_1187_);
lean_inc_ref(v_env_1191_);
v___x_1194_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1191_, v___x_1193_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Lean_privateToUserName_x3f(v_declName_1187_);
if (lean_obj_tag(v___x_1195_) == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
lean_dec_ref(v_env_1191_);
v___x_1196_ = lean_box(v___x_1194_);
v___x_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1196_);
lean_ctor_set(v___x_1197_, 1, v___y_1189_);
return v___x_1197_;
}
else
{
lean_object* v_val_1198_; uint8_t v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v_val_1198_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_val_1198_);
lean_dec_ref_known(v___x_1195_, 1);
v___x_1199_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__0(v_env_1191_, v_val_1198_);
v___x_1200_ = lean_box(v___x_1199_);
v___x_1201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
lean_ctor_set(v___x_1201_, 1, v___y_1189_);
return v___x_1201_;
}
}
else
{
lean_object* v___x_1202_; lean_object* v___x_1203_; 
lean_dec_ref(v_env_1191_);
lean_dec(v_declName_1187_);
v___x_1202_ = lean_box(v___x_1194_);
v___x_1203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1202_);
lean_ctor_set(v___x_1203_, 1, v___y_1189_);
return v___x_1203_;
}
}
else
{
lean_object* v___x_1204_; lean_object* v___x_1205_; 
lean_dec_ref(v_env_1191_);
lean_dec(v_declName_1187_);
v___x_1204_ = lean_box(v___x_1192_);
v___x_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1204_);
lean_ctor_set(v___x_1205_, 1, v___y_1189_);
return v___x_1205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed(lean_object* v_env_1206_, lean_object* v_declName_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1(v_env_1206_, v_declName_1207_, v___y_1208_, v___y_1209_);
lean_dec_ref(v___y_1208_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(lean_object* v_ref_1211_, lean_object* v_msg_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v_toCold_1216_; lean_object* v_currRecDepth_1217_; lean_object* v_ref_1218_; uint16_t v_optionFlags_1219_; uint8_t v_suppressElabErrors_1220_; uint8_t v_checkDeprecated_1221_; uint8_t v_isRecordingDeps_1222_; lean_object* v_ref_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v_toCold_1216_ = lean_ctor_get(v___y_1213_, 0);
v_currRecDepth_1217_ = lean_ctor_get(v___y_1213_, 1);
v_ref_1218_ = lean_ctor_get(v___y_1213_, 2);
v_optionFlags_1219_ = lean_ctor_get_uint16(v___y_1213_, sizeof(void*)*3);
v_suppressElabErrors_1220_ = lean_ctor_get_uint8(v___y_1213_, sizeof(void*)*3 + 2);
v_checkDeprecated_1221_ = lean_ctor_get_uint8(v___y_1213_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1222_ = lean_ctor_get_uint8(v___y_1213_, sizeof(void*)*3 + 4);
v_ref_1223_ = l_Lean_replaceRef(v_ref_1211_, v_ref_1218_);
lean_inc(v_currRecDepth_1217_);
lean_inc_ref(v_toCold_1216_);
v___x_1224_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1224_, 0, v_toCold_1216_);
lean_ctor_set(v___x_1224_, 1, v_currRecDepth_1217_);
lean_ctor_set(v___x_1224_, 2, v_ref_1223_);
lean_ctor_set_uint16(v___x_1224_, sizeof(void*)*3, v_optionFlags_1219_);
lean_ctor_set_uint8(v___x_1224_, sizeof(void*)*3 + 2, v_suppressElabErrors_1220_);
lean_ctor_set_uint8(v___x_1224_, sizeof(void*)*3 + 3, v_checkDeprecated_1221_);
lean_ctor_set_uint8(v___x_1224_, sizeof(void*)*3 + 4, v_isRecordingDeps_1222_);
v___x_1225_ = l_Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1___redArg(v_msg_1212_, v___x_1224_, v___y_1214_);
lean_dec_ref_known(v___x_1224_, 3);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg___boxed(lean_object* v_ref_1226_, lean_object* v_msg_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v_res_1231_; 
v_res_1231_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_ref_1226_, v_msg_1227_, v___y_1228_, v___y_1229_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v_ref_1226_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(lean_object* v_env_1232_, lean_object* v_currNamespace_1233_, lean_object* v_openDecls_1234_, lean_object* v_n_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1238_ = l_Lean_ResolveName_resolveNamespace(v_env_1232_, v_currNamespace_1233_, v_openDecls_1234_, v_n_1235_);
v___x_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
lean_ctor_set(v___x_1239_, 1, v___y_1237_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed(lean_object* v_env_1240_, lean_object* v_currNamespace_1241_, lean_object* v_openDecls_1242_, lean_object* v_n_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5(v_env_1240_, v_currNamespace_1241_, v_openDecls_1242_, v_n_1243_, v___y_1244_, v___y_1245_);
lean_dec_ref(v___y_1244_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(lean_object* v_env_1247_, lean_object* v___x_1248_, lean_object* v_currNamespace_1249_, lean_object* v_openDecls_1250_, lean_object* v_n_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1254_ = l_Lean_ResolveName_resolveGlobalName(v_env_1247_, v___x_1248_, v_currNamespace_1249_, v_openDecls_1250_, v_n_1251_);
v___x_1255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1254_);
lean_ctor_set(v___x_1255_, 1, v___y_1253_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed(lean_object* v_env_1256_, lean_object* v___x_1257_, lean_object* v_currNamespace_1258_, lean_object* v_openDecls_1259_, lean_object* v_n_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4(v_env_1256_, v___x_1257_, v_currNamespace_1258_, v_openDecls_1259_, v_n_1260_, v___y_1261_, v___y_1262_);
lean_dec_ref(v___y_1261_);
lean_dec_ref(v___x_1257_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(lean_object* v_currNamespace_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1267_, 0, v_currNamespace_1264_);
lean_ctor_set(v___x_1267_, 1, v___y_1266_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed(lean_object* v_currNamespace_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3(v_currNamespace_1268_, v___y_1269_, v___y_1270_);
lean_dec_ref(v___y_1269_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(lean_object* v_x_1272_, lean_object* v___y_1273_){
_start:
{
if (lean_obj_tag(v_x_1272_) == 0)
{
lean_object* v_a_1274_; lean_object* v___x_1275_; 
v_a_1274_ = lean_ctor_get(v_x_1272_, 0);
lean_inc(v_a_1274_);
v___x_1275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_a_1274_);
lean_ctor_set(v___x_1275_, 1, v___y_1273_);
return v___x_1275_;
}
else
{
lean_object* v_a_1276_; lean_object* v___x_1277_; 
v_a_1276_ = lean_ctor_get(v_x_1272_, 0);
lean_inc(v_a_1276_);
v___x_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1277_, 0, v_a_1276_);
lean_ctor_set(v___x_1277_, 1, v___y_1273_);
return v___x_1277_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg___boxed(lean_object* v_x_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v_x_1278_, v___y_1279_);
lean_dec_ref(v_x_1278_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(lean_object* v_env_1281_, lean_object* v_stx_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_1281_, v_stx_1282_, v___y_1283_, v___y_1284_);
if (lean_obj_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1286_);
if (lean_obj_tag(v_a_1286_) == 0)
{
lean_object* v_a_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1295_; 
v_a_1287_ = lean_ctor_get(v___x_1285_, 1);
v_isSharedCheck_1295_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1295_ == 0)
{
lean_object* v_unused_1296_; 
v_unused_1296_ = lean_ctor_get(v___x_1285_, 0);
lean_dec(v_unused_1296_);
v___x_1289_ = v___x_1285_;
v_isShared_1290_ = v_isSharedCheck_1295_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_a_1287_);
lean_dec(v___x_1285_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1295_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1291_; lean_object* v___x_1293_; 
v___x_1291_ = lean_box(0);
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 0, v___x_1291_);
v___x_1293_ = v___x_1289_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v___x_1291_);
lean_ctor_set(v_reuseFailAlloc_1294_, 1, v_a_1287_);
v___x_1293_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
return v___x_1293_;
}
}
}
else
{
lean_object* v_val_1297_; lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1325_; 
v_val_1297_ = lean_ctor_get(v_a_1286_, 0);
v_isSharedCheck_1325_ = !lean_is_exclusive(v_a_1286_);
if (v_isSharedCheck_1325_ == 0)
{
v___x_1299_ = v_a_1286_;
v_isShared_1300_ = v_isSharedCheck_1325_;
goto v_resetjp_1298_;
}
else
{
lean_inc(v_val_1297_);
lean_dec(v_a_1286_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1325_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v_snd_1301_; 
v_snd_1301_ = lean_ctor_get(v_val_1297_, 1);
lean_inc(v_snd_1301_);
lean_dec(v_val_1297_);
if (lean_obj_tag(v_snd_1301_) == 0)
{
lean_object* v_a_1302_; lean_object* v_a_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1311_; 
lean_del_object(v___x_1299_);
v_a_1302_ = lean_ctor_get(v___x_1285_, 1);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1285_, 2);
v_a_1303_ = lean_ctor_get(v_snd_1301_, 0);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_snd_1301_);
if (v_isSharedCheck_1311_ == 0)
{
v___x_1305_ = v_snd_1301_;
v_isShared_1306_ = v_isSharedCheck_1311_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_a_1303_);
lean_dec(v_snd_1301_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1311_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___x_1308_; 
if (v_isShared_1306_ == 0)
{
v___x_1308_ = v___x_1305_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_a_1303_);
v___x_1308_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
lean_object* v___x_1309_; 
v___x_1309_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v___x_1308_, v_a_1302_);
lean_dec_ref(v___x_1308_);
return v___x_1309_;
}
}
}
else
{
lean_object* v_a_1312_; lean_object* v_a_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1324_; 
v_a_1312_ = lean_ctor_get(v___x_1285_, 1);
lean_inc(v_a_1312_);
lean_dec_ref_known(v___x_1285_, 2);
v_a_1313_ = lean_ctor_get(v_snd_1301_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_snd_1301_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1315_ = v_snd_1301_;
v_isShared_1316_ = v_isSharedCheck_1324_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_a_1313_);
lean_dec(v_snd_1301_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1324_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v___x_1318_; 
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 0, v_a_1313_);
v___x_1318_ = v___x_1299_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_a_1313_);
v___x_1318_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
lean_object* v___x_1320_; 
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 0, v___x_1318_);
v___x_1320_ = v___x_1315_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1318_);
v___x_1320_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
lean_object* v___x_1321_; 
v___x_1321_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v___x_1320_, v_a_1312_);
lean_dec_ref(v___x_1320_);
return v___x_1321_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1326_; lean_object* v_a_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
v_a_1326_ = lean_ctor_get(v___x_1285_, 0);
v_a_1327_ = lean_ctor_get(v___x_1285_, 1);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v___x_1285_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_a_1327_);
lean_inc(v_a_1326_);
lean_dec(v___x_1285_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_a_1326_);
lean_ctor_set(v_reuseFailAlloc_1333_, 1, v_a_1327_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed(lean_object* v_env_1335_, lean_object* v_stx_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2(v_env_1335_, v_stx_1336_, v___y_1337_, v___y_1338_);
lean_dec_ref(v___y_1337_);
return v_res_1339_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1345_ = l_Lean_maxRecDepthErrorMessage;
v___x_1346_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
return v___x_1346_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1347_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__3);
v___x_1348_ = l_Lean_MessageData_ofFormat(v___x_1347_);
return v___x_1348_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__4);
v___x_1350_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__2));
v___x_1351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
lean_ctor_set(v___x_1351_, 1, v___x_1349_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(lean_object* v_ref_1352_){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1354_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___closed__5);
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v_ref_1352_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
v___x_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1355_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg___boxed(lean_object* v_ref_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_ref_1357_);
return v_res_1359_;
}
}
static double _init_l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1360_; double v___x_1361_; 
v___x_1360_ = lean_unsigned_to_nat(0u);
v___x_1361_ = lean_float_of_nat(v___x_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(lean_object* v_cls_1365_, lean_object* v_msg_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_ref_1370_; lean_object* v___x_1371_; lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1417_; 
v_ref_1370_ = lean_ctor_get(v___y_1367_, 2);
v___x_1371_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v_msg_1366_, v___y_1367_, v___y_1368_);
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1374_ = v___x_1371_;
v_isShared_1375_ = v_isSharedCheck_1417_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v___x_1371_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1417_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1376_; lean_object* v_traceState_1377_; lean_object* v_env_1378_; lean_object* v_nextMacroScope_1379_; lean_object* v_ngen_1380_; lean_object* v_auxDeclNGen_1381_; lean_object* v_cache_1382_; lean_object* v_recordedDeps_1383_; lean_object* v_messages_1384_; lean_object* v_infoState_1385_; lean_object* v_snapshotTasks_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1416_; 
v___x_1376_ = lean_st_ref_take(v___y_1368_);
v_traceState_1377_ = lean_ctor_get(v___x_1376_, 4);
v_env_1378_ = lean_ctor_get(v___x_1376_, 0);
v_nextMacroScope_1379_ = lean_ctor_get(v___x_1376_, 1);
v_ngen_1380_ = lean_ctor_get(v___x_1376_, 2);
v_auxDeclNGen_1381_ = lean_ctor_get(v___x_1376_, 3);
v_cache_1382_ = lean_ctor_get(v___x_1376_, 5);
v_recordedDeps_1383_ = lean_ctor_get(v___x_1376_, 6);
v_messages_1384_ = lean_ctor_get(v___x_1376_, 7);
v_infoState_1385_ = lean_ctor_get(v___x_1376_, 8);
v_snapshotTasks_1386_ = lean_ctor_get(v___x_1376_, 9);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1376_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1388_ = v___x_1376_;
v_isShared_1389_ = v_isSharedCheck_1416_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_snapshotTasks_1386_);
lean_inc(v_infoState_1385_);
lean_inc(v_messages_1384_);
lean_inc(v_recordedDeps_1383_);
lean_inc(v_cache_1382_);
lean_inc(v_traceState_1377_);
lean_inc(v_auxDeclNGen_1381_);
lean_inc(v_ngen_1380_);
lean_inc(v_nextMacroScope_1379_);
lean_inc(v_env_1378_);
lean_dec(v___x_1376_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1416_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
uint64_t v_tid_1390_; lean_object* v_traces_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1415_; 
v_tid_1390_ = lean_ctor_get_uint64(v_traceState_1377_, sizeof(void*)*1);
v_traces_1391_ = lean_ctor_get(v_traceState_1377_, 0);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_traceState_1377_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1393_ = v_traceState_1377_;
v_isShared_1394_ = v_isSharedCheck_1415_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_traces_1391_);
lean_dec(v_traceState_1377_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1415_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; double v___x_1397_; uint8_t v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1406_; 
v___x_1395_ = lean_box(0);
v___x_1396_ = lean_box(0);
v___x_1397_ = lean_float_once(&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0, &l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__0);
v___x_1398_ = 0;
v___x_1399_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
v___x_1400_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1400_, 0, v_cls_1365_);
lean_ctor_set(v___x_1400_, 1, v___x_1396_);
lean_ctor_set(v___x_1400_, 2, v___x_1399_);
lean_ctor_set_float(v___x_1400_, sizeof(void*)*3, v___x_1397_);
lean_ctor_set_float(v___x_1400_, sizeof(void*)*3 + 8, v___x_1397_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*3 + 16, v___x_1398_);
v___x_1401_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__2));
v___x_1402_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1400_);
lean_ctor_set(v___x_1402_, 1, v_a_1372_);
lean_ctor_set(v___x_1402_, 2, v___x_1401_);
lean_inc(v_ref_1370_);
v___x_1403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1403_, 0, v_ref_1370_);
lean_ctor_set(v___x_1403_, 1, v___x_1402_);
v___x_1404_ = l_Lean_PersistentArray_push___redArg(v_traces_1391_, v___x_1403_);
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 0, v___x_1404_);
v___x_1406_ = v___x_1393_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1404_);
lean_ctor_set_uint64(v_reuseFailAlloc_1414_, sizeof(void*)*1, v_tid_1390_);
v___x_1406_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1408_; 
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 4, v___x_1406_);
v___x_1408_ = v___x_1388_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_env_1378_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_nextMacroScope_1379_);
lean_ctor_set(v_reuseFailAlloc_1413_, 2, v_ngen_1380_);
lean_ctor_set(v_reuseFailAlloc_1413_, 3, v_auxDeclNGen_1381_);
lean_ctor_set(v_reuseFailAlloc_1413_, 4, v___x_1406_);
lean_ctor_set(v_reuseFailAlloc_1413_, 5, v_cache_1382_);
lean_ctor_set(v_reuseFailAlloc_1413_, 6, v_recordedDeps_1383_);
lean_ctor_set(v_reuseFailAlloc_1413_, 7, v_messages_1384_);
lean_ctor_set(v_reuseFailAlloc_1413_, 8, v_infoState_1385_);
lean_ctor_set(v_reuseFailAlloc_1413_, 9, v_snapshotTasks_1386_);
v___x_1408_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
lean_object* v___x_1409_; lean_object* v___x_1411_; 
v___x_1409_ = lean_st_ref_put(v___y_1368_, v___x_1408_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 0, v___x_1395_);
v___x_1411_ = v___x_1374_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1395_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___boxed(lean_object* v_cls_1418_, lean_object* v_msg_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v_res_1423_; 
v_res_1423_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_cls_1418_, v_msg_1419_, v___y_1420_, v___y_1421_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
return v_res_1423_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(lean_object* v_as_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
if (lean_obj_tag(v_as_1427_) == 0)
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = lean_box(0);
v___x_1432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1432_, 0, v___x_1431_);
return v___x_1432_;
}
else
{
lean_object* v_toCold_1433_; lean_object* v_options_1434_; uint8_t v_hasTrace_1435_; 
v_toCold_1433_ = lean_ctor_get(v___y_1428_, 0);
v_options_1434_ = lean_ctor_get(v_toCold_1433_, 2);
v_hasTrace_1435_ = lean_ctor_get_uint8(v_options_1434_, sizeof(void*)*1);
if (v_hasTrace_1435_ == 0)
{
lean_object* v_tail_1436_; 
v_tail_1436_ = lean_ctor_get(v_as_1427_, 1);
lean_inc(v_tail_1436_);
lean_dec_ref_known(v_as_1427_, 2);
v_as_1427_ = v_tail_1436_;
goto _start;
}
else
{
lean_object* v_head_1438_; lean_object* v_tail_1439_; lean_object* v_fst_1440_; lean_object* v_snd_1441_; lean_object* v_inheritedTraceOptions_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; 
v_head_1438_ = lean_ctor_get(v_as_1427_, 0);
lean_inc(v_head_1438_);
v_tail_1439_ = lean_ctor_get(v_as_1427_, 1);
lean_inc(v_tail_1439_);
lean_dec_ref_known(v_as_1427_, 2);
v_fst_1440_ = lean_ctor_get(v_head_1438_, 0);
lean_inc_n(v_fst_1440_, 2);
v_snd_1441_ = lean_ctor_get(v_head_1438_, 1);
lean_inc(v_snd_1441_);
lean_dec(v_head_1438_);
v_inheritedTraceOptions_1442_ = lean_ctor_get(v_toCold_1433_, 11);
v___x_1443_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1));
v___x_1444_ = l_Lean_Name_append(v___x_1443_, v_fst_1440_);
v___x_1445_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1442_, v_options_1434_, v___x_1444_);
lean_dec(v___x_1444_);
if (v___x_1445_ == 0)
{
lean_dec(v_snd_1441_);
lean_dec(v_fst_1440_);
v_as_1427_ = v_tail_1439_;
goto _start;
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
v___x_1447_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1447_, 0, v_snd_1441_);
v___x_1448_ = l_Lean_MessageData_ofFormat(v___x_1447_);
v___x_1449_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_fst_1440_, v___x_1448_, v___y_1428_, v___y_1429_);
if (lean_obj_tag(v___x_1449_) == 0)
{
lean_dec_ref_known(v___x_1449_, 1);
v_as_1427_ = v_tail_1439_;
goto _start;
}
else
{
lean_dec(v_tail_1439_);
return v___x_1449_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___boxed(lean_object* v_as_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(v_as_1451_, v___y_1452_, v___y_1453_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
return v_res_1455_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(lean_object* v_keys_1456_, lean_object* v_i_1457_, lean_object* v_k_1458_){
_start:
{
lean_object* v___x_1459_; uint8_t v___x_1460_; 
v___x_1459_ = lean_array_get_size(v_keys_1456_);
v___x_1460_ = lean_nat_dec_lt(v_i_1457_, v___x_1459_);
if (v___x_1460_ == 0)
{
lean_dec(v_i_1457_);
return v___x_1460_;
}
else
{
lean_object* v_k_x27_1461_; uint8_t v___x_1462_; 
v_k_x27_1461_ = lean_array_fget_borrowed(v_keys_1456_, v_i_1457_);
v___x_1462_ = l_Lean_instBEqExtraModUse_beq(v_k_1458_, v_k_x27_1461_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = lean_unsigned_to_nat(1u);
v___x_1464_ = lean_nat_add(v_i_1457_, v___x_1463_);
lean_dec(v_i_1457_);
v_i_1457_ = v___x_1464_;
goto _start;
}
else
{
lean_dec(v_i_1457_);
return v___x_1460_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg___boxed(lean_object* v_keys_1466_, lean_object* v_i_1467_, lean_object* v_k_1468_){
_start:
{
uint8_t v_res_1469_; lean_object* v_r_1470_; 
v_res_1469_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_keys_1466_, v_i_1467_, v_k_1468_);
lean_dec_ref(v_k_1468_);
lean_dec_ref(v_keys_1466_);
v_r_1470_ = lean_box(v_res_1469_);
return v_r_1470_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(lean_object* v_x_1471_, size_t v_x_1472_, lean_object* v_x_1473_){
_start:
{
if (lean_obj_tag(v_x_1471_) == 0)
{
lean_object* v_es_1474_; lean_object* v___x_1475_; size_t v___x_1476_; size_t v___x_1477_; lean_object* v_j_1478_; lean_object* v___x_1479_; 
v_es_1474_ = lean_ctor_get(v_x_1471_, 0);
v___x_1475_ = lean_box(2);
v___x_1476_ = ((size_t)31ULL);
v___x_1477_ = lean_usize_land(v_x_1472_, v___x_1476_);
v_j_1478_ = lean_usize_to_nat(v___x_1477_);
v___x_1479_ = lean_array_get_borrowed(v___x_1475_, v_es_1474_, v_j_1478_);
lean_dec(v_j_1478_);
switch(lean_obj_tag(v___x_1479_))
{
case 0:
{
lean_object* v_key_1480_; uint8_t v___x_1481_; 
v_key_1480_ = lean_ctor_get(v___x_1479_, 0);
v___x_1481_ = l_Lean_instBEqExtraModUse_beq(v_x_1473_, v_key_1480_);
return v___x_1481_;
}
case 1:
{
lean_object* v_node_1482_; size_t v___x_1483_; size_t v___x_1484_; 
v_node_1482_ = lean_ctor_get(v___x_1479_, 0);
v___x_1483_ = ((size_t)5ULL);
v___x_1484_ = lean_usize_shift_right(v_x_1472_, v___x_1483_);
v_x_1471_ = v_node_1482_;
v_x_1472_ = v___x_1484_;
goto _start;
}
default: 
{
uint8_t v___x_1486_; 
v___x_1486_ = 0;
return v___x_1486_;
}
}
}
else
{
lean_object* v_ks_1487_; lean_object* v___x_1488_; uint8_t v___x_1489_; 
v_ks_1487_ = lean_ctor_get(v_x_1471_, 0);
v___x_1488_ = lean_unsigned_to_nat(0u);
v___x_1489_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_ks_1487_, v___x_1488_, v_x_1473_);
return v___x_1489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_x_1490_, lean_object* v_x_1491_, lean_object* v_x_1492_){
_start:
{
size_t v_x_10488__boxed_1493_; uint8_t v_res_1494_; lean_object* v_r_1495_; 
v_x_10488__boxed_1493_ = lean_unbox_usize(v_x_1491_);
lean_dec(v_x_1491_);
v_res_1494_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_1490_, v_x_10488__boxed_1493_, v_x_1492_);
lean_dec_ref(v_x_1492_);
lean_dec_ref(v_x_1490_);
v_r_1495_ = lean_box(v_res_1494_);
return v_r_1495_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(lean_object* v_x_1496_, lean_object* v_x_1497_){
_start:
{
uint64_t v___x_1498_; size_t v___x_1499_; uint8_t v___x_1500_; 
v___x_1498_ = l_Lean_instHashableExtraModUse_hash(v_x_1497_);
v___x_1499_ = lean_uint64_to_usize(v___x_1498_);
v___x_1500_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_1496_, v___x_1499_, v_x_1497_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_x_1501_, lean_object* v_x_1502_){
_start:
{
uint8_t v_res_1503_; lean_object* v_r_1504_; 
v_res_1503_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v_x_1501_, v_x_1502_);
lean_dec_ref(v_x_1502_);
lean_dec_ref(v_x_1501_);
v_r_1504_ = lean_box(v_res_1503_);
return v_r_1504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0(lean_object* v___x_1505_, lean_object* v_entry_1506_, lean_object* v_s_1507_){
_start:
{
lean_object* v_addEntryFn_1508_; lean_object* v_importedEntries_1509_; lean_object* v_state_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1518_; 
v_addEntryFn_1508_ = lean_ctor_get(v___x_1505_, 3);
lean_inc(v_addEntryFn_1508_);
lean_dec_ref(v___x_1505_);
v_importedEntries_1509_ = lean_ctor_get(v_s_1507_, 0);
v_state_1510_ = lean_ctor_get(v_s_1507_, 1);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_s_1507_);
if (v_isSharedCheck_1518_ == 0)
{
v___x_1512_ = v_s_1507_;
v_isShared_1513_ = v_isSharedCheck_1518_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_state_1510_);
lean_inc(v_importedEntries_1509_);
lean_dec(v_s_1507_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1518_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v_state_1514_; lean_object* v___x_1516_; 
v_state_1514_ = lean_apply_2(v_addEntryFn_1508_, v_state_1510_, v_entry_1506_);
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 1, v_state_1514_);
v___x_1516_ = v___x_1512_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v_importedEntries_1509_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_state_1514_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
return v___x_1516_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
v___x_1519_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_1520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
return v___x_1520_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__0);
v___x_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v___x_1521_);
return v___x_1522_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_1523_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6(void){
_start:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__5));
v___x_1529_ = l_Lean_stringToMessageData(v___x_1528_);
return v___x_1529_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8(void){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__7));
v___x_1532_ = l_Lean_stringToMessageData(v___x_1531_);
return v___x_1532_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9(void){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
v___x_1534_ = l_Lean_stringToMessageData(v___x_1533_);
return v___x_1534_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10(void){
_start:
{
lean_object* v_cls_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v_cls_1535_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4));
v___x_1536_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__1));
v___x_1537_ = l_Lean_Name_append(v___x_1536_, v_cls_1535_);
return v___x_1537_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12(void){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__11));
v___x_1540_ = l_Lean_stringToMessageData(v___x_1539_);
return v___x_1540_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14(void){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__13));
v___x_1543_ = l_Lean_stringToMessageData(v___x_1542_);
return v___x_1543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(lean_object* v_mod_1548_, uint8_t v_isMeta_1549_, lean_object* v_hint_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v_env_1572_; uint8_t v_isExporting_1573_; lean_object* v_entry_1574_; lean_object* v___x_1575_; lean_object* v_env_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1570_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__2);
v___x_1571_ = lean_st_ref_get(v___y_1552_);
v_env_1572_ = lean_ctor_get(v___x_1571_, 0);
lean_inc_ref(v_env_1572_);
lean_dec(v___x_1571_);
v_isExporting_1573_ = lean_ctor_get_uint8(v_env_1572_, sizeof(void*)*13);
lean_dec_ref(v_env_1572_);
lean_inc(v_mod_1548_);
v_entry_1574_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_1574_, 0, v_mod_1548_);
lean_ctor_set_uint8(v_entry_1574_, sizeof(void*)*1, v_isExporting_1573_);
lean_ctor_set_uint8(v_entry_1574_, sizeof(void*)*1 + 1, v_isMeta_1549_);
v___x_1575_ = lean_st_ref_get(v___y_1552_);
v_env_1576_ = lean_ctor_get(v___x_1575_, 0);
lean_inc_ref(v_env_1576_);
lean_dec(v___x_1575_);
v___x_1577_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v___x_1578_ = lean_box(1);
v___x_1579_ = lean_box(0);
v___x_1580_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1570_, v___x_1577_, v_env_1576_, v___x_1578_, v___x_1579_);
v___x_1581_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v___x_1580_, v_entry_1574_);
lean_dec(v___x_1580_);
if (v___x_1581_ == 0)
{
lean_object* v_toCold_1582_; lean_object* v_options_1583_; lean_object* v_inheritedTraceOptions_1584_; uint8_t v_hasTrace_1585_; lean_object* v___f_1586_; uint8_t v___x_1587_; lean_object* v___y_1589_; 
v_toCold_1582_ = lean_ctor_get(v___y_1551_, 0);
v_options_1583_ = lean_ctor_get(v_toCold_1582_, 2);
v_inheritedTraceOptions_1584_ = lean_ctor_get(v_toCold_1582_, 11);
v_hasTrace_1585_ = lean_ctor_get_uint8(v_options_1583_, sizeof(void*)*1);
v___f_1586_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___lam__0), 3, 2);
lean_closure_set(v___f_1586_, 0, v___x_1577_);
lean_closure_set(v___f_1586_, 1, v_entry_1574_);
v___x_1587_ = 1;
if (v_hasTrace_1585_ == 0)
{
lean_dec(v_hint_1550_);
lean_dec(v_mod_1548_);
v___y_1589_ = v___y_1552_;
goto v___jp_1588_;
}
else
{
lean_object* v_cls_1607_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___x_1627_; uint8_t v___x_1628_; 
v_cls_1607_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__4));
v___x_1627_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__10);
v___x_1628_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1584_, v_options_1583_, v___x_1627_);
if (v___x_1628_ == 0)
{
lean_dec(v_hint_1550_);
lean_dec(v_mod_1548_);
v___y_1589_ = v___y_1552_;
goto v___jp_1588_;
}
else
{
lean_object* v___x_1629_; lean_object* v___y_1631_; 
v___x_1629_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__12);
if (v_isExporting_1573_ == 0)
{
lean_object* v___x_1638_; 
v___x_1638_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__17));
v___y_1631_ = v___x_1638_;
goto v___jp_1630_;
}
else
{
lean_object* v___x_1639_; 
v___x_1639_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__18));
v___y_1631_ = v___x_1639_;
goto v___jp_1630_;
}
v___jp_1630_:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
lean_inc_ref(v___y_1631_);
v___x_1632_ = l_Lean_stringToMessageData(v___y_1631_);
v___x_1633_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1629_);
lean_ctor_set(v___x_1633_, 1, v___x_1632_);
v___x_1634_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__14);
v___x_1635_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1633_);
lean_ctor_set(v___x_1635_, 1, v___x_1634_);
if (v_isMeta_1549_ == 0)
{
lean_object* v___x_1636_; 
v___x_1636_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__15));
v___y_1614_ = v___x_1635_;
v___y_1615_ = v___x_1636_;
goto v___jp_1613_;
}
else
{
lean_object* v___x_1637_; 
v___x_1637_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__16));
v___y_1614_ = v___x_1635_;
v___y_1615_ = v___x_1637_;
goto v___jp_1613_;
}
}
}
v___jp_1608_:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1611_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1611_, 0, v___y_1609_);
lean_ctor_set(v___x_1611_, 1, v___y_1610_);
v___x_1612_ = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0(v_cls_1607_, v___x_1611_, v___y_1551_, v___y_1552_);
if (lean_obj_tag(v___x_1612_) == 0)
{
lean_dec_ref_known(v___x_1612_, 1);
v___y_1589_ = v___y_1552_;
goto v___jp_1588_;
}
else
{
lean_dec_ref(v___f_1586_);
return v___x_1612_;
}
}
v___jp_1613_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; uint8_t v___x_1622_; 
lean_inc_ref(v___y_1615_);
v___x_1616_ = l_Lean_stringToMessageData(v___y_1615_);
v___x_1617_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1617_, 0, v___y_1614_);
lean_ctor_set(v___x_1617_, 1, v___x_1616_);
v___x_1618_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__6);
v___x_1619_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1617_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
v___x_1620_ = l_Lean_MessageData_ofName(v_mod_1548_);
v___x_1621_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1619_);
lean_ctor_set(v___x_1621_, 1, v___x_1620_);
v___x_1622_ = l_Lean_Name_isAnonymous(v_hint_1550_);
if (v___x_1622_ == 0)
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1623_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__8);
v___x_1624_ = l_Lean_MessageData_ofName(v_hint_1550_);
v___x_1625_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1623_);
lean_ctor_set(v___x_1625_, 1, v___x_1624_);
v___y_1609_ = v___x_1621_;
v___y_1610_ = v___x_1625_;
goto v___jp_1608_;
}
else
{
lean_object* v___x_1626_; 
lean_dec(v_hint_1550_);
v___x_1626_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9);
v___y_1609_ = v___x_1621_;
v___y_1610_ = v___x_1626_;
goto v___jp_1608_;
}
}
}
v___jp_1588_:
{
lean_object* v___x_1590_; lean_object* v_toEnvExtension_1591_; lean_object* v_env_1592_; lean_object* v_nextMacroScope_1593_; lean_object* v_ngen_1594_; lean_object* v_auxDeclNGen_1595_; lean_object* v_traceState_1596_; lean_object* v_recordedDeps_1597_; lean_object* v_messages_1598_; lean_object* v_infoState_1599_; lean_object* v_snapshotTasks_1600_; lean_object* v_asyncMode_1601_; uint8_t v_logWrites_1602_; lean_object* v___x_1603_; 
v___x_1590_ = lean_st_ref_take(v___y_1589_);
v_toEnvExtension_1591_ = lean_ctor_get(v___x_1577_, 0);
v_env_1592_ = lean_ctor_get(v___x_1590_, 0);
lean_inc_ref(v_env_1592_);
v_nextMacroScope_1593_ = lean_ctor_get(v___x_1590_, 1);
lean_inc(v_nextMacroScope_1593_);
v_ngen_1594_ = lean_ctor_get(v___x_1590_, 2);
lean_inc_ref(v_ngen_1594_);
v_auxDeclNGen_1595_ = lean_ctor_get(v___x_1590_, 3);
lean_inc_ref(v_auxDeclNGen_1595_);
v_traceState_1596_ = lean_ctor_get(v___x_1590_, 4);
lean_inc_ref(v_traceState_1596_);
v_recordedDeps_1597_ = lean_ctor_get(v___x_1590_, 6);
lean_inc_ref(v_recordedDeps_1597_);
v_messages_1598_ = lean_ctor_get(v___x_1590_, 7);
lean_inc_ref(v_messages_1598_);
v_infoState_1599_ = lean_ctor_get(v___x_1590_, 8);
lean_inc_ref(v_infoState_1599_);
v_snapshotTasks_1600_ = lean_ctor_get(v___x_1590_, 9);
lean_inc_ref(v_snapshotTasks_1600_);
lean_dec(v___x_1590_);
v_asyncMode_1601_ = lean_ctor_get(v_toEnvExtension_1591_, 2);
v_logWrites_1602_ = lean_ctor_get_uint8(v_toEnvExtension_1591_, sizeof(void*)*6);
v___x_1603_ = lean_box(0);
if (v_logWrites_1602_ == 0)
{
lean_object* v___x_1604_; 
lean_inc_ref(v_toEnvExtension_1591_);
v___x_1604_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1591_, v_env_1592_, v___f_1586_, v_asyncMode_1601_, v___x_1579_, v___x_1587_);
v___y_1555_ = v___x_1603_;
v___y_1556_ = v_snapshotTasks_1600_;
v___y_1557_ = v_auxDeclNGen_1595_;
v___y_1558_ = v_nextMacroScope_1593_;
v___y_1559_ = v_traceState_1596_;
v___y_1560_ = v_ngen_1594_;
v___y_1561_ = v___y_1589_;
v___y_1562_ = v_recordedDeps_1597_;
v___y_1563_ = v_infoState_1599_;
v___y_1564_ = v_messages_1598_;
v___y_1565_ = v___x_1604_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
lean_inc_ref_n(v_toEnvExtension_1591_, 2);
v___x_1605_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1591_, v_env_1592_);
lean_dec_ref(v_env_1592_);
v___x_1606_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1591_, v___x_1605_, v___f_1586_, v_asyncMode_1601_, v___x_1579_, v___x_1587_);
v___y_1555_ = v___x_1603_;
v___y_1556_ = v_snapshotTasks_1600_;
v___y_1557_ = v_auxDeclNGen_1595_;
v___y_1558_ = v_nextMacroScope_1593_;
v___y_1559_ = v_traceState_1596_;
v___y_1560_ = v_ngen_1594_;
v___y_1561_ = v___y_1589_;
v___y_1562_ = v_recordedDeps_1597_;
v___y_1563_ = v_infoState_1599_;
v___y_1564_ = v_messages_1598_;
v___y_1565_ = v___x_1606_;
goto v___jp_1554_;
}
}
}
else
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
lean_dec_ref_known(v_entry_1574_, 1);
lean_dec(v_hint_1550_);
lean_dec(v_mod_1548_);
v___x_1640_ = lean_box(0);
v___x_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1640_);
return v___x_1641_;
}
v___jp_1554_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1566_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__1);
v___x_1567_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1567_, 0, v___y_1565_);
lean_ctor_set(v___x_1567_, 1, v___y_1558_);
lean_ctor_set(v___x_1567_, 2, v___y_1560_);
lean_ctor_set(v___x_1567_, 3, v___y_1557_);
lean_ctor_set(v___x_1567_, 4, v___y_1559_);
lean_ctor_set(v___x_1567_, 5, v___x_1566_);
lean_ctor_set(v___x_1567_, 6, v___y_1562_);
lean_ctor_set(v___x_1567_, 7, v___y_1564_);
lean_ctor_set(v___x_1567_, 8, v___y_1563_);
lean_ctor_set(v___x_1567_, 9, v___y_1556_);
v___x_1568_ = lean_st_ref_put(v___y_1561_, v___x_1567_);
v___x_1569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1569_, 0, v___y_1555_);
return v___x_1569_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___boxed(lean_object* v_mod_1642_, lean_object* v_isMeta_1643_, lean_object* v_hint_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_){
_start:
{
uint8_t v_isMeta_boxed_1648_; lean_object* v_res_1649_; 
v_isMeta_boxed_1648_ = lean_unbox(v_isMeta_1643_);
v_res_1649_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_mod_1642_, v_isMeta_boxed_1648_, v_hint_1644_, v___y_1645_, v___y_1646_);
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(lean_object* v_a_1650_, lean_object* v_x_1651_){
_start:
{
if (lean_obj_tag(v_x_1651_) == 0)
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_box(0);
return v___x_1652_;
}
else
{
lean_object* v_key_1653_; lean_object* v_value_1654_; lean_object* v_tail_1655_; uint8_t v___x_1656_; 
v_key_1653_ = lean_ctor_get(v_x_1651_, 0);
v_value_1654_ = lean_ctor_get(v_x_1651_, 1);
v_tail_1655_ = lean_ctor_get(v_x_1651_, 2);
v___x_1656_ = lean_name_eq(v_key_1653_, v_a_1650_);
if (v___x_1656_ == 0)
{
v_x_1651_ = v_tail_1655_;
goto _start;
}
else
{
lean_object* v___x_1658_; 
lean_inc(v_value_1654_);
v___x_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1658_, 0, v_value_1654_);
return v___x_1658_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg___boxed(lean_object* v_a_1659_, lean_object* v_x_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_1659_, v_x_1660_);
lean_dec(v_x_1660_);
lean_dec(v_a_1659_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(lean_object* v_m_1662_, lean_object* v_a_1663_){
_start:
{
lean_object* v_buckets_1664_; lean_object* v___x_1665_; uint64_t v___y_1667_; 
v_buckets_1664_ = lean_ctor_get(v_m_1662_, 1);
v___x_1665_ = lean_array_get_size(v_buckets_1664_);
if (lean_obj_tag(v_a_1663_) == 0)
{
uint64_t v___x_1681_; 
v___x_1681_ = 1723ULL;
v___y_1667_ = v___x_1681_;
goto v___jp_1666_;
}
else
{
uint64_t v_hash_1682_; 
v_hash_1682_ = lean_ctor_get_uint64(v_a_1663_, sizeof(void*)*2);
v___y_1667_ = v_hash_1682_;
goto v___jp_1666_;
}
v___jp_1666_:
{
uint64_t v___x_1668_; uint64_t v___x_1669_; uint64_t v_fold_1670_; uint64_t v___x_1671_; uint64_t v___x_1672_; uint64_t v___x_1673_; size_t v___x_1674_; size_t v___x_1675_; size_t v___x_1676_; size_t v___x_1677_; size_t v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1668_ = 32ULL;
v___x_1669_ = lean_uint64_shift_right(v___y_1667_, v___x_1668_);
v_fold_1670_ = lean_uint64_xor(v___y_1667_, v___x_1669_);
v___x_1671_ = 16ULL;
v___x_1672_ = lean_uint64_shift_right(v_fold_1670_, v___x_1671_);
v___x_1673_ = lean_uint64_xor(v_fold_1670_, v___x_1672_);
v___x_1674_ = lean_uint64_to_usize(v___x_1673_);
v___x_1675_ = lean_usize_of_nat(v___x_1665_);
v___x_1676_ = ((size_t)1ULL);
v___x_1677_ = lean_usize_sub(v___x_1675_, v___x_1676_);
v___x_1678_ = lean_usize_land(v___x_1674_, v___x_1677_);
v___x_1679_ = lean_array_uget_borrowed(v_buckets_1664_, v___x_1678_);
v___x_1680_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_1663_, v___x_1679_);
return v___x_1680_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_m_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v_m_1683_, v_a_1684_);
lean_dec(v_a_1684_);
lean_dec_ref(v_m_1683_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(lean_object* v___x_1686_, lean_object* v_declName_1687_, lean_object* v_as_1688_, size_t v_sz_1689_, size_t v_i_1690_, lean_object* v_b_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
uint8_t v___x_1695_; 
v___x_1695_ = lean_usize_dec_lt(v_i_1690_, v_sz_1689_);
if (v___x_1695_ == 0)
{
lean_object* v___x_1696_; 
lean_dec(v_declName_1687_);
v___x_1696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1696_, 0, v_b_1691_);
return v___x_1696_;
}
else
{
lean_object* v___x_1697_; lean_object* v_modules_1698_; lean_object* v___x_1699_; lean_object* v_a_1700_; lean_object* v___x_1701_; lean_object* v_toImport_1702_; lean_object* v_module_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; lean_object* v___x_1706_; 
v___x_1697_ = l_Lean_Environment_header(v___x_1686_);
v_modules_1698_ = lean_ctor_get(v___x_1697_, 3);
lean_inc_ref(v_modules_1698_);
lean_dec_ref(v___x_1697_);
v___x_1699_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_1700_ = lean_array_uget_borrowed(v_as_1688_, v_i_1690_);
v___x_1701_ = lean_array_get(v___x_1699_, v_modules_1698_, v_a_1700_);
lean_dec_ref(v_modules_1698_);
v_toImport_1702_ = lean_ctor_get(v___x_1701_, 0);
lean_inc_ref(v_toImport_1702_);
lean_dec(v___x_1701_);
v_module_1703_ = lean_ctor_get(v_toImport_1702_, 0);
lean_inc(v_module_1703_);
lean_dec_ref(v_toImport_1702_);
v___x_1704_ = lean_box(0);
v___x_1705_ = 0;
lean_inc(v_declName_1687_);
v___x_1706_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_module_1703_, v___x_1705_, v_declName_1687_, v___y_1692_, v___y_1693_);
if (lean_obj_tag(v___x_1706_) == 0)
{
size_t v___x_1707_; size_t v___x_1708_; 
lean_dec_ref_known(v___x_1706_, 1);
v___x_1707_ = ((size_t)1ULL);
v___x_1708_ = lean_usize_add(v_i_1690_, v___x_1707_);
v_i_1690_ = v___x_1708_;
v_b_1691_ = v___x_1704_;
goto _start;
}
else
{
lean_dec(v_declName_1687_);
return v___x_1706_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4___boxed(lean_object* v___x_1710_, lean_object* v_declName_1711_, lean_object* v_as_1712_, lean_object* v_sz_1713_, lean_object* v_i_1714_, lean_object* v_b_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
size_t v_sz_boxed_1719_; size_t v_i_boxed_1720_; lean_object* v_res_1721_; 
v_sz_boxed_1719_ = lean_unbox_usize(v_sz_1713_);
lean_dec(v_sz_1713_);
v_i_boxed_1720_ = lean_unbox_usize(v_i_1714_);
lean_dec(v_i_1714_);
v_res_1721_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(v___x_1710_, v_declName_1711_, v_as_1712_, v_sz_boxed_1719_, v_i_boxed_1720_, v_b_1715_, v___y_1716_, v___y_1717_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec_ref(v_as_1712_);
lean_dec_ref(v___x_1710_);
return v_res_1721_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(lean_object* v_declName_1725_, uint8_t v_isMeta_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v_env_1735_; lean_object* v___y_1737_; lean_object* v___x_1750_; 
v___x_1730_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__0);
v___x_1731_ = lean_st_ref_get(v___y_1728_);
v_env_1735_ = lean_ctor_get(v___x_1731_, 0);
lean_inc_ref(v_env_1735_);
lean_dec(v___x_1731_);
v___x_1750_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1735_, v_declName_1725_);
if (lean_obj_tag(v___x_1750_) == 0)
{
lean_dec_ref(v_env_1735_);
lean_dec(v_declName_1725_);
goto v___jp_1732_;
}
else
{
lean_object* v_val_1751_; lean_object* v___x_1752_; lean_object* v_modules_1753_; lean_object* v___x_1754_; uint8_t v___x_1755_; 
v_val_1751_ = lean_ctor_get(v___x_1750_, 0);
lean_inc(v_val_1751_);
lean_dec_ref_known(v___x_1750_, 1);
v___x_1752_ = l_Lean_Environment_header(v_env_1735_);
v_modules_1753_ = lean_ctor_get(v___x_1752_, 3);
lean_inc_ref(v_modules_1753_);
lean_dec_ref(v___x_1752_);
v___x_1754_ = lean_array_get_size(v_modules_1753_);
v___x_1755_ = lean_nat_dec_lt(v_val_1751_, v___x_1754_);
if (v___x_1755_ == 0)
{
lean_dec_ref(v_modules_1753_);
lean_dec(v_val_1751_);
lean_dec_ref(v_env_1735_);
lean_dec(v_declName_1725_);
goto v___jp_1732_;
}
else
{
lean_object* v___x_1756_; lean_object* v___x_1757_; uint8_t v___y_1759_; 
v___x_1756_ = lean_array_fget(v_modules_1753_, v_val_1751_);
lean_dec(v_val_1751_);
lean_dec_ref(v_modules_1753_);
v___x_1757_ = lean_st_ref_get(v___y_1728_);
if (v_isMeta_1726_ == 0)
{
lean_dec(v___x_1757_);
v___y_1759_ = v_isMeta_1726_;
goto v___jp_1758_;
}
else
{
lean_object* v_env_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; 
v_env_1770_ = lean_ctor_get(v___x_1757_, 0);
lean_inc_ref(v_env_1770_);
lean_dec(v___x_1757_);
v___x_1771_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1770_, v_declName_1725_);
lean_inc(v_declName_1725_);
v___x_1772_ = l_Lean_isMarkedMeta(v_env_1770_, v_declName_1725_, v___x_1771_);
lean_dec(v___x_1771_);
if (v___x_1772_ == 0)
{
v___y_1759_ = v_isMeta_1726_;
goto v___jp_1758_;
}
else
{
uint8_t v___x_1773_; 
v___x_1773_ = 0;
v___y_1759_ = v___x_1773_;
goto v___jp_1758_;
}
}
v___jp_1758_:
{
lean_object* v_toImport_1760_; lean_object* v_module_1761_; lean_object* v___x_1762_; 
v_toImport_1760_ = lean_ctor_get(v___x_1756_, 0);
lean_inc_ref(v_toImport_1760_);
lean_dec(v___x_1756_);
v_module_1761_ = lean_ctor_get(v_toImport_1760_, 0);
lean_inc(v_module_1761_);
lean_dec_ref(v_toImport_1760_);
lean_inc(v_declName_1725_);
v___x_1762_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3(v_module_1761_, v___y_1759_, v_declName_1725_, v___y_1727_, v___y_1728_);
if (lean_obj_tag(v___x_1762_) == 0)
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
lean_dec_ref_known(v___x_1762_, 1);
v___x_1763_ = l_Lean_indirectModUseExt;
v___x_1764_ = lean_box(1);
v___x_1765_ = lean_box(0);
lean_inc_ref(v_env_1735_);
v___x_1766_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1730_, v___x_1763_, v_env_1735_, v___x_1764_, v___x_1765_);
v___x_1767_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v___x_1766_, v_declName_1725_);
lean_dec(v___x_1766_);
if (lean_obj_tag(v___x_1767_) == 0)
{
lean_object* v___x_1768_; 
v___x_1768_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___closed__1));
v___y_1737_ = v___x_1768_;
goto v___jp_1736_;
}
else
{
lean_object* v_val_1769_; 
v_val_1769_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_val_1769_);
lean_dec_ref_known(v___x_1767_, 1);
v___y_1737_ = v_val_1769_;
goto v___jp_1736_;
}
}
else
{
lean_dec_ref(v_env_1735_);
lean_dec(v_declName_1725_);
return v___x_1762_;
}
}
}
}
v___jp_1732_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1733_ = lean_box(0);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
return v___x_1734_;
}
v___jp_1736_:
{
lean_object* v___x_1738_; size_t v_sz_1739_; size_t v___x_1740_; lean_object* v___x_1741_; 
v___x_1738_ = lean_box(0);
v_sz_1739_ = lean_array_size(v___y_1737_);
v___x_1740_ = ((size_t)0ULL);
v___x_1741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__4(v_env_1735_, v_declName_1725_, v___y_1737_, v_sz_1739_, v___x_1740_, v___x_1738_, v___y_1727_, v___y_1728_);
lean_dec_ref(v___y_1737_);
lean_dec_ref(v_env_1735_);
if (lean_obj_tag(v___x_1741_) == 0)
{
lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1748_; 
v_isSharedCheck_1748_ = !lean_is_exclusive(v___x_1741_);
if (v_isSharedCheck_1748_ == 0)
{
lean_object* v_unused_1749_; 
v_unused_1749_ = lean_ctor_get(v___x_1741_, 0);
lean_dec(v_unused_1749_);
v___x_1743_ = v___x_1741_;
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
else
{
lean_dec(v___x_1741_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1748_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1746_; 
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 0, v___x_1738_);
v___x_1746_ = v___x_1743_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___x_1738_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
return v___x_1746_;
}
}
}
else
{
return v___x_1741_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2___boxed(lean_object* v_declName_1774_, lean_object* v_isMeta_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
uint8_t v_isMeta_boxed_1779_; lean_object* v_res_1780_; 
v_isMeta_boxed_1779_ = lean_unbox(v_isMeta_1775_);
v_res_1780_ = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(v_declName_1774_, v_isMeta_boxed_1779_, v___y_1776_, v___y_1777_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(lean_object* v_as_x27_1781_, lean_object* v_b_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_){
_start:
{
if (lean_obj_tag(v_as_x27_1781_) == 0)
{
lean_object* v___x_1786_; 
v___x_1786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1786_, 0, v_b_1782_);
return v___x_1786_;
}
else
{
lean_object* v_head_1787_; lean_object* v_tail_1788_; lean_object* v___x_1789_; uint8_t v___x_1790_; lean_object* v___x_1791_; 
v_head_1787_ = lean_ctor_get(v_as_x27_1781_, 0);
v_tail_1788_ = lean_ctor_get(v_as_x27_1781_, 1);
v___x_1789_ = lean_box(0);
v___x_1790_ = 1;
lean_inc(v_head_1787_);
v___x_1791_ = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2(v_head_1787_, v___x_1790_, v___y_1783_, v___y_1784_);
if (lean_obj_tag(v___x_1791_) == 0)
{
lean_dec_ref_known(v___x_1791_, 1);
v_as_x27_1781_ = v_tail_1788_;
v_b_1782_ = v___x_1789_;
goto _start;
}
else
{
return v___x_1791_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg___boxed(lean_object* v_as_x27_1793_, lean_object* v_b_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_as_x27_1793_, v_b_1794_, v___y_1795_, v___y_1796_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec(v_as_x27_1793_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(lean_object* v_x_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
lean_object* v___x_1804_; lean_object* v_toCold_1805_; lean_object* v_env_1806_; lean_object* v_currRecDepth_1807_; lean_object* v_ref_1808_; lean_object* v_maxRecDepth_1809_; lean_object* v_currNamespace_1810_; lean_object* v_openDecls_1811_; lean_object* v_quotContext_1812_; lean_object* v_currMacroScope_1813_; lean_object* v___f_1814_; lean_object* v___f_1815_; lean_object* v___x_1816_; lean_object* v___f_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; lean_object* v_methods_1820_; lean_object* v___x_1821_; lean_object* v_nextMacroScope_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1804_ = lean_st_ref_get(v___y_1802_);
v_toCold_1805_ = lean_ctor_get(v___y_1801_, 0);
v_env_1806_ = lean_ctor_get(v___x_1804_, 0);
lean_inc_ref_n(v_env_1806_, 4);
lean_dec(v___x_1804_);
v_currRecDepth_1807_ = lean_ctor_get(v___y_1801_, 1);
v_ref_1808_ = lean_ctor_get(v___y_1801_, 2);
v_maxRecDepth_1809_ = lean_ctor_get(v_toCold_1805_, 3);
v_currNamespace_1810_ = lean_ctor_get(v_toCold_1805_, 4);
v_openDecls_1811_ = lean_ctor_get(v_toCold_1805_, 5);
v_quotContext_1812_ = lean_ctor_get(v_toCold_1805_, 8);
v_currMacroScope_1813_ = lean_ctor_get(v_toCold_1805_, 9);
v___f_1814_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_1814_, 0, v_env_1806_);
v___f_1815_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_1815_, 0, v_env_1806_);
v___x_1816_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1801_);
lean_inc_n(v_currNamespace_1810_, 3);
v___f_1817_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1817_, 0, v_currNamespace_1810_);
lean_inc_n(v_openDecls_1811_, 2);
v___f_1818_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_1818_, 0, v_env_1806_);
lean_closure_set(v___f_1818_, 1, v___x_1816_);
lean_closure_set(v___f_1818_, 2, v_currNamespace_1810_);
lean_closure_set(v___f_1818_, 3, v_openDecls_1811_);
v___f_1819_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_1819_, 0, v_env_1806_);
lean_closure_set(v___f_1819_, 1, v_currNamespace_1810_);
lean_closure_set(v___f_1819_, 2, v_openDecls_1811_);
v_methods_1820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_1820_, 0, v___f_1815_);
lean_ctor_set(v_methods_1820_, 1, v___f_1817_);
lean_ctor_set(v_methods_1820_, 2, v___f_1814_);
lean_ctor_set(v_methods_1820_, 3, v___f_1819_);
lean_ctor_set(v_methods_1820_, 4, v___f_1818_);
v___x_1821_ = lean_st_ref_get(v___y_1802_);
v_nextMacroScope_1822_ = lean_ctor_get(v___x_1821_, 1);
lean_inc(v_nextMacroScope_1822_);
lean_dec(v___x_1821_);
lean_inc(v_ref_1808_);
lean_inc(v_maxRecDepth_1809_);
lean_inc(v_currRecDepth_1807_);
lean_inc(v_currMacroScope_1813_);
lean_inc(v_quotContext_1812_);
v___x_1823_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1823_, 0, v_methods_1820_);
lean_ctor_set(v___x_1823_, 1, v_quotContext_1812_);
lean_ctor_set(v___x_1823_, 2, v_currMacroScope_1813_);
lean_ctor_set(v___x_1823_, 3, v_currRecDepth_1807_);
lean_ctor_set(v___x_1823_, 4, v_maxRecDepth_1809_);
lean_ctor_set(v___x_1823_, 5, v_ref_1808_);
v___x_1824_ = lean_box(0);
v___x_1825_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1825_, 0, v_nextMacroScope_1822_);
lean_ctor_set(v___x_1825_, 1, v___x_1824_);
lean_ctor_set(v___x_1825_, 2, v___x_1824_);
v___x_1826_ = lean_apply_2(v_x_1800_, v___x_1823_, v___x_1825_);
if (lean_obj_tag(v___x_1826_) == 0)
{
lean_object* v_a_1827_; lean_object* v_a_1828_; lean_object* v_macroScope_1829_; lean_object* v_traceMsgs_1830_; lean_object* v_expandedMacroDecls_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v_a_1827_ = lean_ctor_get(v___x_1826_, 1);
lean_inc(v_a_1827_);
v_a_1828_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_a_1828_);
lean_dec_ref_known(v___x_1826_, 2);
v_macroScope_1829_ = lean_ctor_get(v_a_1827_, 0);
lean_inc(v_macroScope_1829_);
v_traceMsgs_1830_ = lean_ctor_get(v_a_1827_, 1);
lean_inc(v_traceMsgs_1830_);
v_expandedMacroDecls_1831_ = lean_ctor_get(v_a_1827_, 2);
lean_inc(v_expandedMacroDecls_1831_);
lean_dec(v_a_1827_);
v___x_1832_ = lean_box(0);
v___x_1833_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_expandedMacroDecls_1831_, v___x_1832_, v___y_1801_, v___y_1802_);
lean_dec(v_expandedMacroDecls_1831_);
if (lean_obj_tag(v___x_1833_) == 0)
{
lean_object* v___x_1834_; lean_object* v_env_1835_; lean_object* v_ngen_1836_; lean_object* v_auxDeclNGen_1837_; lean_object* v_traceState_1838_; lean_object* v_cache_1839_; lean_object* v_recordedDeps_1840_; lean_object* v_messages_1841_; lean_object* v_infoState_1842_; lean_object* v_snapshotTasks_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1869_; 
lean_dec_ref_known(v___x_1833_, 1);
v___x_1834_ = lean_st_ref_take(v___y_1802_);
v_env_1835_ = lean_ctor_get(v___x_1834_, 0);
v_ngen_1836_ = lean_ctor_get(v___x_1834_, 2);
v_auxDeclNGen_1837_ = lean_ctor_get(v___x_1834_, 3);
v_traceState_1838_ = lean_ctor_get(v___x_1834_, 4);
v_cache_1839_ = lean_ctor_get(v___x_1834_, 5);
v_recordedDeps_1840_ = lean_ctor_get(v___x_1834_, 6);
v_messages_1841_ = lean_ctor_get(v___x_1834_, 7);
v_infoState_1842_ = lean_ctor_get(v___x_1834_, 8);
v_snapshotTasks_1843_ = lean_ctor_get(v___x_1834_, 9);
v_isSharedCheck_1869_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1869_ == 0)
{
lean_object* v_unused_1870_; 
v_unused_1870_ = lean_ctor_get(v___x_1834_, 1);
lean_dec(v_unused_1870_);
v___x_1845_ = v___x_1834_;
v_isShared_1846_ = v_isSharedCheck_1869_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_snapshotTasks_1843_);
lean_inc(v_infoState_1842_);
lean_inc(v_messages_1841_);
lean_inc(v_recordedDeps_1840_);
lean_inc(v_cache_1839_);
lean_inc(v_traceState_1838_);
lean_inc(v_auxDeclNGen_1837_);
lean_inc(v_ngen_1836_);
lean_inc(v_env_1835_);
lean_dec(v___x_1834_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1869_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1848_; 
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 1, v_macroScope_1829_);
v___x_1848_ = v___x_1845_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_env_1835_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_macroScope_1829_);
lean_ctor_set(v_reuseFailAlloc_1868_, 2, v_ngen_1836_);
lean_ctor_set(v_reuseFailAlloc_1868_, 3, v_auxDeclNGen_1837_);
lean_ctor_set(v_reuseFailAlloc_1868_, 4, v_traceState_1838_);
lean_ctor_set(v_reuseFailAlloc_1868_, 5, v_cache_1839_);
lean_ctor_set(v_reuseFailAlloc_1868_, 6, v_recordedDeps_1840_);
lean_ctor_set(v_reuseFailAlloc_1868_, 7, v_messages_1841_);
lean_ctor_set(v_reuseFailAlloc_1868_, 8, v_infoState_1842_);
lean_ctor_set(v_reuseFailAlloc_1868_, 9, v_snapshotTasks_1843_);
v___x_1848_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1849_ = lean_st_ref_put(v___y_1802_, v___x_1848_);
v___x_1850_ = l_List_reverse___redArg(v_traceMsgs_1830_);
v___x_1851_ = l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4(v___x_1850_, v___y_1801_, v___y_1802_);
if (lean_obj_tag(v___x_1851_) == 0)
{
lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1858_; 
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1851_);
if (v_isSharedCheck_1858_ == 0)
{
lean_object* v_unused_1859_; 
v_unused_1859_ = lean_ctor_get(v___x_1851_, 0);
lean_dec(v_unused_1859_);
v___x_1853_ = v___x_1851_;
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
else
{
lean_dec(v___x_1851_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1856_; 
if (v_isShared_1854_ == 0)
{
lean_ctor_set(v___x_1853_, 0, v_a_1828_);
v___x_1856_ = v___x_1853_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_a_1828_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
else
{
lean_object* v_a_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1867_; 
lean_dec(v_a_1828_);
v_a_1860_ = lean_ctor_get(v___x_1851_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1851_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1862_ = v___x_1851_;
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_a_1860_);
lean_dec(v___x_1851_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1867_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1865_; 
if (v_isShared_1863_ == 0)
{
v___x_1865_ = v___x_1862_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_a_1860_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
}
}
else
{
lean_object* v_a_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1878_; 
lean_dec(v_traceMsgs_1830_);
lean_dec(v_macroScope_1829_);
lean_dec(v_a_1828_);
v_a_1871_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1873_ = v___x_1833_;
v_isShared_1874_ = v_isSharedCheck_1878_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_a_1871_);
lean_dec(v___x_1833_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1878_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v___x_1876_; 
if (v_isShared_1874_ == 0)
{
v___x_1876_ = v___x_1873_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_a_1871_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
return v___x_1876_;
}
}
}
}
else
{
lean_object* v_a_1879_; 
v_a_1879_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_a_1879_);
lean_dec_ref_known(v___x_1826_, 2);
if (lean_obj_tag(v_a_1879_) == 0)
{
lean_object* v_a_1880_; lean_object* v_a_1881_; lean_object* v___x_1882_; uint8_t v___x_1883_; 
v_a_1880_ = lean_ctor_get(v_a_1879_, 0);
lean_inc(v_a_1880_);
v_a_1881_ = lean_ctor_get(v_a_1879_, 1);
lean_inc_ref(v_a_1881_);
lean_dec_ref_known(v_a_1879_, 2);
v___x_1882_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___closed__0));
v___x_1883_ = lean_string_dec_eq(v_a_1881_, v___x_1882_);
if (v___x_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1884_, 0, v_a_1881_);
v___x_1885_ = l_Lean_MessageData_ofFormat(v___x_1884_);
v___x_1886_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_a_1880_, v___x_1885_, v___y_1801_, v___y_1802_);
lean_dec(v_a_1880_);
return v___x_1886_;
}
else
{
lean_object* v___x_1887_; 
lean_dec_ref(v_a_1881_);
v___x_1887_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_a_1880_);
return v___x_1887_;
}
}
else
{
lean_object* v___x_1888_; 
v___x_1888_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
return v___x_1888_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg___boxed(lean_object* v_x_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_){
_start:
{
lean_object* v_res_1893_; 
v_res_1893_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v_x_1889_, v___y_1890_, v___y_1891_);
lean_dec(v___y_1891_);
lean_dec_ref(v___y_1890_);
return v_res_1893_;
}
}
static lean_object* _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2(void){
_start:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; 
v___x_1897_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__1));
v___x_1898_ = l_Lean_MessageData_ofFormat(v___x_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(lean_object* v_stx_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_){
_start:
{
lean_object* v___y_1904_; lean_object* v_a_1905_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v_env_1914_; lean_object* v___x_1915_; lean_object* v_toEnvExtension_1916_; lean_object* v_asyncMode_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1909_ = lean_box(1);
v___x_1910_ = lean_st_ref_get(v_a_1901_);
v_env_1914_ = lean_ctor_get(v___x_1910_, 0);
lean_inc_ref_n(v_env_1914_, 2);
lean_dec(v___x_1910_);
v___x_1915_ = l_Lean_Elab_deprecatedSyntaxReplacementExt;
v_toEnvExtension_1916_ = lean_ctor_get(v___x_1915_, 0);
v_asyncMode_1917_ = lean_ctor_get(v_toEnvExtension_1916_, 2);
v___x_1918_ = lean_box(0);
v___x_1919_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1909_, v___x_1915_, v_env_1914_, v_asyncMode_1917_, v___x_1918_);
lean_inc(v_stx_1899_);
v___x_1920_ = l_Lean_Syntax_getKind(v_stx_1899_);
v___x_1921_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1919_, v___x_1920_);
lean_dec(v___x_1919_);
if (lean_obj_tag(v___x_1921_) == 1)
{
lean_object* v_val_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_2026_; 
v_val_1922_ = lean_ctor_get(v___x_1921_, 0);
v_isSharedCheck_2026_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_2026_ == 0)
{
v___x_1924_ = v___x_1921_;
v_isShared_1925_ = v_isSharedCheck_2026_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_val_1922_);
lean_dec(v___x_1921_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_2026_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1926_ = l_Lean_Parser_getSyntaxNodeKindCategories(v_env_1914_, v___x_1920_);
v___x_1927_ = lean_array_get_size(v___x_1926_);
v___x_1928_ = lean_unsigned_to_nat(1u);
v___x_1929_ = lean_nat_dec_eq(v___x_1927_, v___x_1928_);
if (v___x_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v___x_1932_; 
lean_dec_ref(v___x_1926_);
lean_dec(v_val_1922_);
lean_dec(v_stx_1899_);
v___x_1930_ = l_Lean_MessageData_nil;
if (v_isShared_1925_ == 0)
{
lean_ctor_set_tag(v___x_1924_, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1930_);
v___x_1932_ = v___x_1924_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___x_1930_);
v___x_1932_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return v___x_1932_;
}
}
else
{
lean_object* v___x_1934_; 
v___x_1934_ = l_Lean_Syntax_getRange_x3f(v_stx_1899_, v___x_1929_);
if (lean_obj_tag(v___x_1934_) == 1)
{
lean_object* v_toCold_1935_; lean_object* v_val_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_2021_; 
lean_del_object(v___x_1924_);
v_toCold_1935_ = lean_ctor_get(v_a_1900_, 0);
v_val_1936_ = lean_ctor_get(v___x_1934_, 0);
v_isSharedCheck_2021_ = !lean_is_exclusive(v___x_1934_);
if (v_isSharedCheck_2021_ == 0)
{
v___x_1938_ = v___x_1934_;
v_isShared_1939_ = v_isSharedCheck_2021_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_val_1936_);
lean_dec(v___x_1934_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_2021_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v_currRecDepth_1940_; lean_object* v_ref_1941_; uint16_t v_optionFlags_1942_; uint8_t v_suppressElabErrors_1943_; uint8_t v_checkDeprecated_1944_; uint8_t v_isRecordingDeps_1945_; lean_object* v_fileMap_1946_; lean_object* v___x_1947_; 
v_currRecDepth_1940_ = lean_ctor_get(v_a_1900_, 1);
v_ref_1941_ = lean_ctor_get(v_a_1900_, 2);
v_optionFlags_1942_ = lean_ctor_get_uint16(v_a_1900_, sizeof(void*)*3);
v_suppressElabErrors_1943_ = lean_ctor_get_uint8(v_a_1900_, sizeof(void*)*3 + 2);
v_checkDeprecated_1944_ = lean_ctor_get_uint8(v_a_1900_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1945_ = lean_ctor_get_uint8(v_a_1900_, sizeof(void*)*3 + 4);
v_fileMap_1946_ = lean_ctor_get(v_toCold_1935_, 1);
v___x_1947_ = l_Lean_Syntax_getSubstring_x3f(v_stx_1899_, v___x_1929_, v___x_1929_);
if (lean_obj_tag(v___x_1947_) == 0)
{
lean_del_object(v___x_1938_);
lean_dec(v_val_1936_);
lean_dec_ref(v___x_1926_);
lean_dec(v_val_1922_);
lean_dec(v_stx_1899_);
goto v___jp_1911_;
}
else
{
lean_object* v_val_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_2020_; 
v_val_1948_ = lean_ctor_get(v___x_1947_, 0);
v_isSharedCheck_2020_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_1950_ = v___x_1947_;
v_isShared_1951_ = v_isSharedCheck_2020_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_val_1948_);
lean_dec(v___x_1947_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_2020_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v_str_1952_; lean_object* v_source_1953_; uint8_t v___x_1954_; 
v_str_1952_ = lean_ctor_get(v_val_1948_, 0);
lean_inc_ref(v_str_1952_);
lean_dec(v_val_1948_);
v_source_1953_ = lean_ctor_get(v_fileMap_1946_, 0);
v___x_1954_ = lean_string_dec_eq(v_str_1952_, v_source_1953_);
lean_dec_ref(v_str_1952_);
if (v___x_1954_ == 0)
{
lean_del_object(v___x_1950_);
lean_del_object(v___x_1938_);
lean_dec(v_val_1936_);
lean_dec_ref(v___x_1926_);
lean_dec(v_val_1922_);
lean_dec(v_stx_1899_);
goto v___jp_1911_;
}
else
{
lean_object* v___x_1955_; lean_object* v___f_1956_; lean_object* v___x_1957_; 
v___x_1955_ = lean_box(v___x_1954_);
v___f_1956_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1956_, 0, v___x_1955_);
lean_inc(v_stx_1899_);
v___x_1957_ = l_Lean_Syntax_find_x3f(v_stx_1899_, v___f_1956_);
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v___x_1958_; lean_object* v___x_1959_; uint8_t v___x_1960_; lean_object* v___x_1961_; 
v___x_1958_ = lean_unsigned_to_nat(0u);
v___x_1959_ = lean_array_fget(v___x_1926_, v___x_1958_);
lean_dec_ref(v___x_1926_);
v___x_1960_ = 0;
v___x_1961_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe(v_val_1922_, v_a_1900_, v_a_1901_);
if (lean_obj_tag(v___x_1961_) == 0)
{
lean_object* v_a_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v_ref_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
lean_inc(v_a_1962_);
lean_dec_ref_known(v___x_1961_, 1);
lean_inc(v_stx_1899_);
v___x_1963_ = l_Lean_Syntax_unsetTrailing(v_stx_1899_);
v___x_1964_ = lean_apply_1(v_a_1962_, v___x_1963_);
v_ref_1965_ = l_Lean_replaceRef(v_stx_1899_, v_ref_1941_);
lean_inc(v_currRecDepth_1940_);
lean_inc_ref(v_toCold_1935_);
v___x_1966_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1966_, 0, v_toCold_1935_);
lean_ctor_set(v___x_1966_, 1, v_currRecDepth_1940_);
lean_ctor_set(v___x_1966_, 2, v_ref_1965_);
lean_ctor_set_uint16(v___x_1966_, sizeof(void*)*3, v_optionFlags_1942_);
lean_ctor_set_uint8(v___x_1966_, sizeof(void*)*3 + 2, v_suppressElabErrors_1943_);
lean_ctor_set_uint8(v___x_1966_, sizeof(void*)*3 + 3, v_checkDeprecated_1944_);
lean_ctor_set_uint8(v___x_1966_, sizeof(void*)*3 + 4, v_isRecordingDeps_1945_);
v___x_1967_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v___x_1964_, v___x_1966_, v_a_1901_);
lean_dec_ref_known(v___x_1966_, 3);
if (lean_obj_tag(v___x_1967_) == 0)
{
lean_object* v_a_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v_a_1968_ = lean_ctor_get(v___x_1967_, 0);
lean_inc(v_a_1968_);
lean_dec_ref_known(v___x_1967_, 1);
v___x_1969_ = l_Lean_Syntax_eraseQuoteMacroScopes(v_a_1968_);
lean_inc(v_stx_1899_);
v___x_1970_ = l_Lean_Elab_DeprecatedSyntax_formatReplacement(v___x_1959_, v_stx_1899_, v___x_1969_, v_val_1936_, v_a_1900_, v_a_1901_);
if (lean_obj_tag(v___x_1970_) == 0)
{
lean_object* v_a_1971_; lean_object* v___x_1972_; lean_object* v___x_1974_; 
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
lean_inc(v_a_1971_);
lean_dec_ref_known(v___x_1970_, 1);
v___x_1972_ = lean_obj_once(&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2, &l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2_once, _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___closed__2);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 0, v_a_1971_);
v___x_1974_ = v___x_1938_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1986_; 
v_reuseFailAlloc_1986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1986_, 0, v_a_1971_);
v___x_1974_ = v_reuseFailAlloc_1986_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; uint8_t v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1975_ = lean_box(0);
v___x_1976_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1974_);
lean_ctor_set(v___x_1976_, 1, v___x_1975_);
lean_ctor_set(v___x_1976_, 2, v___x_1975_);
lean_ctor_set(v___x_1976_, 3, v___x_1975_);
lean_ctor_set(v___x_1976_, 4, v___x_1975_);
lean_ctor_set(v___x_1976_, 5, v___x_1975_);
v___x_1977_ = 0;
v___x_1978_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1978_, 0, v___x_1976_);
lean_ctor_set(v___x_1978_, 1, v___x_1957_);
lean_ctor_set(v___x_1978_, 2, v___x_1957_);
lean_ctor_set_uint8(v___x_1978_, sizeof(void*)*3, v___x_1977_);
v___x_1979_ = lean_mk_empty_array_with_capacity(v___x_1928_);
v___x_1980_ = lean_array_push(v___x_1979_, v___x_1978_);
if (v_isShared_1951_ == 0)
{
lean_ctor_set(v___x_1950_, 0, v_stx_1899_);
v___x_1982_ = v___x_1950_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_stx_1899_);
v___x_1982_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
lean_object* v___x_1983_; 
v___x_1983_ = l_Lean_MessageData_hint(v___x_1972_, v___x_1980_, v___x_1982_, v___x_1975_, v___x_1960_, v_a_1900_, v_a_1901_);
lean_dec_ref(v___x_1980_);
if (lean_obj_tag(v___x_1983_) == 0)
{
return v___x_1983_;
}
else
{
lean_object* v_a_1984_; 
v_a_1984_ = lean_ctor_get(v___x_1983_, 0);
lean_inc(v_a_1984_);
v___y_1904_ = v___x_1983_;
v_a_1905_ = v_a_1984_;
goto v___jp_1903_;
}
}
}
}
else
{
lean_object* v_a_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1994_; 
lean_del_object(v___x_1950_);
lean_del_object(v___x_1938_);
lean_dec(v_stx_1899_);
v_a_1987_ = lean_ctor_get(v___x_1970_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1989_ = v___x_1970_;
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_a_1987_);
lean_dec(v___x_1970_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1992_; 
lean_inc(v_a_1987_);
if (v_isShared_1990_ == 0)
{
v___x_1992_ = v___x_1989_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_a_1987_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
v___y_1904_ = v___x_1992_;
v_a_1905_ = v_a_1987_;
goto v___jp_1903_;
}
}
}
}
else
{
lean_object* v_a_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2002_; 
lean_dec(v___x_1959_);
lean_del_object(v___x_1950_);
lean_del_object(v___x_1938_);
lean_dec(v_val_1936_);
lean_dec(v_stx_1899_);
v_a_1995_ = lean_ctor_get(v___x_1967_, 0);
v_isSharedCheck_2002_ = !lean_is_exclusive(v___x_1967_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1997_ = v___x_1967_;
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_a_1995_);
lean_dec(v___x_1967_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2002_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_2000_; 
lean_inc(v_a_1995_);
if (v_isShared_1998_ == 0)
{
v___x_2000_ = v___x_1997_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v_a_1995_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
v___y_1904_ = v___x_2000_;
v_a_1905_ = v_a_1995_;
goto v___jp_1903_;
}
}
}
}
else
{
lean_object* v_a_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2010_; 
lean_dec(v___x_1959_);
lean_del_object(v___x_1950_);
lean_del_object(v___x_1938_);
lean_dec(v_val_1936_);
lean_dec(v_stx_1899_);
v_a_2003_ = lean_ctor_get(v___x_1961_, 0);
v_isSharedCheck_2010_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_2010_ == 0)
{
v___x_2005_ = v___x_1961_;
v_isShared_2006_ = v_isSharedCheck_2010_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_a_2003_);
lean_dec(v___x_1961_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2010_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2008_; 
lean_inc(v_a_2003_);
if (v_isShared_2006_ == 0)
{
v___x_2008_ = v___x_2005_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_a_2003_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
v___y_1904_ = v___x_2008_;
v_a_1905_ = v_a_2003_;
goto v___jp_1903_;
}
}
}
}
else
{
lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2018_; 
lean_del_object(v___x_1950_);
lean_del_object(v___x_1938_);
lean_dec(v_val_1936_);
lean_dec_ref(v___x_1926_);
lean_dec(v_val_1922_);
lean_dec(v_stx_1899_);
v_isSharedCheck_2018_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_2018_ == 0)
{
lean_object* v_unused_2019_; 
v_unused_2019_ = lean_ctor_get(v___x_1957_, 0);
lean_dec(v_unused_2019_);
v___x_2012_ = v___x_1957_;
v_isShared_2013_ = v_isSharedCheck_2018_;
goto v_resetjp_2011_;
}
else
{
lean_dec(v___x_1957_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2018_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___x_2014_; lean_object* v___x_2016_; 
v___x_2014_ = l_Lean_MessageData_nil;
if (v_isShared_2013_ == 0)
{
lean_ctor_set_tag(v___x_2012_, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2014_);
v___x_2016_ = v___x_2012_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v___x_2014_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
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
lean_object* v___x_2022_; lean_object* v___x_2024_; 
lean_dec(v___x_1934_);
lean_dec_ref(v___x_1926_);
lean_dec(v_val_1922_);
lean_dec(v_stx_1899_);
v___x_2022_ = l_Lean_MessageData_nil;
if (v_isShared_1925_ == 0)
{
lean_ctor_set_tag(v___x_1924_, 0);
lean_ctor_set(v___x_1924_, 0, v___x_2022_);
v___x_2024_ = v___x_1924_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v___x_2022_);
v___x_2024_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
return v___x_2024_;
}
}
}
}
}
else
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
lean_dec(v___x_1921_);
lean_dec(v___x_1920_);
lean_dec_ref(v_env_1914_);
lean_dec(v_stx_1899_);
v___x_2027_ = l_Lean_MessageData_nil;
v___x_2028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2027_);
return v___x_2028_;
}
v___jp_1903_:
{
uint8_t v___x_1906_; 
v___x_1906_ = l_Lean_Exception_isInterrupt(v_a_1905_);
lean_dec_ref(v_a_1905_);
if (v___x_1906_ == 0)
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
lean_dec_ref(v___y_1904_);
v___x_1907_ = l_Lean_MessageData_nil;
v___x_1908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1907_);
return v___x_1908_;
}
else
{
return v___y_1904_;
}
}
v___jp_1911_:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1912_ = l_Lean_MessageData_nil;
v___x_1913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
return v___x_1913_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint___boxed(lean_object* v_stx_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2029_, v_a_2030_, v_a_2031_);
lean_dec(v_a_2031_);
lean_dec_ref(v_a_2030_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(lean_object* v_00_u03b1_2034_, lean_object* v_x_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v___x_2038_; 
v___x_2038_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___redArg(v_x_2035_, v___y_2037_);
return v___x_2038_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2039_, lean_object* v_x_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__1(v_00_u03b1_2039_, v_x_2040_, v___y_2041_, v___y_2042_);
lean_dec_ref(v___y_2041_);
lean_dec_ref(v_x_2040_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(lean_object* v_00_u03b1_2044_, lean_object* v_ref_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
lean_object* v___x_2049_; 
v___x_2049_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___redArg(v_ref_2045_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6___boxed(lean_object* v_00_u03b1_2050_, lean_object* v_ref_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__6(v_00_u03b1_2050_, v_ref_2051_, v___y_2052_, v___y_2053_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(lean_object* v_00_u03b1_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
lean_object* v___x_2060_; 
v___x_2060_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___redArg();
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7___boxed(lean_object* v_00_u03b1_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_){
_start:
{
lean_object* v_res_2065_; 
v_res_2065_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__7(v_00_u03b1_2061_, v___y_2062_, v___y_2063_);
lean_dec(v___y_2063_);
lean_dec_ref(v___y_2062_);
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(lean_object* v_00_u03b1_2066_, lean_object* v_x_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v___x_2071_; 
v___x_2071_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___redArg(v_x_2067_, v___y_2068_, v___y_2069_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0___boxed(lean_object* v_00_u03b1_2072_, lean_object* v_x_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l_Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0(v_00_u03b1_2072_, v_x_2073_, v___y_2074_, v___y_2075_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(lean_object* v_as_2078_, lean_object* v_as_x27_2079_, lean_object* v_b_2080_, lean_object* v_a_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___redArg(v_as_x27_2079_, v_b_2080_, v___y_2082_, v___y_2083_);
return v___x_2085_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3___boxed(lean_object* v_as_2086_, lean_object* v_as_x27_2087_, lean_object* v_b_2088_, lean_object* v_a_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_res_2093_; 
v_res_2093_ = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__3(v_as_2086_, v_as_x27_2087_, v_b_2088_, v_a_2089_, v___y_2090_, v___y_2091_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v_as_x27_2087_);
lean_dec(v_as_2086_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(lean_object* v_00_u03b1_2094_, lean_object* v_ref_2095_, lean_object* v_msg_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_){
_start:
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___redArg(v_ref_2095_, v_msg_2096_, v___y_2097_, v___y_2098_);
return v___x_2100_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5___boxed(lean_object* v_00_u03b1_2101_, lean_object* v_ref_2102_, lean_object* v_msg_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__5(v_00_u03b1_2101_, v_ref_2102_, v_msg_2103_, v___y_2104_, v___y_2105_);
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
lean_dec(v_ref_2102_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_2108_, lean_object* v_m_2109_, lean_object* v_a_2110_){
_start:
{
lean_object* v___x_2111_; 
v___x_2111_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___redArg(v_m_2109_, v_a_2110_);
return v___x_2111_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2112_, lean_object* v_m_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5(v_00_u03b2_2112_, v_m_2113_, v_a_2114_);
lean_dec(v_a_2114_);
lean_dec_ref(v_m_2113_);
return v_res_2115_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_2116_, lean_object* v_x_2117_, lean_object* v_x_2118_){
_start:
{
uint8_t v___x_2119_; 
v___x_2119_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___redArg(v_x_2117_, v_x_2118_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_2120_, lean_object* v_x_2121_, lean_object* v_x_2122_){
_start:
{
uint8_t v_res_2123_; lean_object* v_r_2124_; 
v_res_2123_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6(v_00_u03b2_2120_, v_x_2121_, v_x_2122_);
lean_dec_ref(v_x_2122_);
lean_dec_ref(v_x_2121_);
v_r_2124_ = lean_box(v_res_2123_);
return v_r_2124_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(lean_object* v_00_u03b2_2125_, lean_object* v_a_2126_, lean_object* v_x_2127_){
_start:
{
lean_object* v___x_2128_; 
v___x_2128_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___redArg(v_a_2126_, v_x_2127_);
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2129_, lean_object* v_a_2130_, lean_object* v_x_2131_){
_start:
{
lean_object* v_res_2132_; 
v_res_2132_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__5_spec__9(v_00_u03b2_2129_, v_a_2130_, v_x_2131_);
lean_dec(v_x_2131_);
lean_dec(v_a_2130_);
return v_res_2132_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_2133_, lean_object* v_x_2134_, size_t v_x_2135_, lean_object* v_x_2136_){
_start:
{
uint8_t v___x_2137_; 
v___x_2137_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___redArg(v_x_2134_, v_x_2135_, v_x_2136_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2138_, lean_object* v_x_2139_, lean_object* v_x_2140_, lean_object* v_x_2141_){
_start:
{
size_t v_x_11475__boxed_2142_; uint8_t v_res_2143_; lean_object* v_r_2144_; 
v_x_11475__boxed_2142_ = lean_unbox_usize(v_x_2140_);
lean_dec(v_x_2140_);
v_res_2143_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10(v_00_u03b2_2138_, v_x_2139_, v_x_11475__boxed_2142_, v_x_2141_);
lean_dec_ref(v_x_2141_);
lean_dec_ref(v_x_2139_);
v_r_2144_ = lean_box(v_res_2143_);
return v_r_2144_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(lean_object* v_00_u03b2_2145_, lean_object* v_keys_2146_, lean_object* v_vals_2147_, lean_object* v_heq_2148_, lean_object* v_i_2149_, lean_object* v_k_2150_){
_start:
{
uint8_t v___x_2151_; 
v___x_2151_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___redArg(v_keys_2146_, v_i_2149_, v_k_2150_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13___boxed(lean_object* v_00_u03b2_2152_, lean_object* v_keys_2153_, lean_object* v_vals_2154_, lean_object* v_heq_2155_, lean_object* v_i_2156_, lean_object* v_k_2157_){
_start:
{
uint8_t v_res_2158_; lean_object* v_r_2159_; 
v_res_2158_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3_spec__6_spec__10_spec__13(v_00_u03b2_2152_, v_keys_2153_, v_vals_2154_, v_heq_2155_, v_i_2156_, v_k_2157_);
lean_dec_ref(v_k_2157_);
lean_dec_ref(v_vals_2154_);
lean_dec_ref(v_keys_2153_);
v_r_2159_ = lean_box(v_res_2158_);
return v_r_2159_;
}
}
static lean_object* _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__0));
v___x_2162_ = l_Lean_stringToMessageData(v___x_2161_);
return v___x_2162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(lean_object* v_entry_2163_){
_start:
{
lean_object* v_text_x3f_2164_; 
v_text_x3f_2164_ = lean_ctor_get(v_entry_2163_, 1);
lean_inc(v_text_x3f_2164_);
lean_dec_ref(v_entry_2163_);
if (lean_obj_tag(v_text_x3f_2164_) == 0)
{
lean_object* v___x_2165_; 
v___x_2165_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9);
return v___x_2165_;
}
else
{
lean_object* v_val_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v_val_2166_ = lean_ctor_get(v_text_x3f_2164_, 0);
lean_inc(v_val_2166_);
lean_dec_ref_known(v_text_x3f_2164_, 1);
v___x_2167_ = lean_obj_once(&l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1, &l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1_once, _init_l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix___closed__1);
v___x_2168_ = l_Lean_stringToMessageData(v_val_2166_);
v___x_2169_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2167_);
lean_ctor_set(v___x_2169_, 1, v___x_2168_);
return v___x_2169_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(lean_object* v_o_2170_, lean_object* v___y_2171_){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v_env_2175_; lean_object* v___x_2176_; lean_object* v_toEnvExtension_2177_; lean_object* v_asyncMode_2178_; lean_object* v___x_2179_; uint8_t v___x_2180_; lean_object* v___x_2181_; lean_object* v_merged_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2190_; 
v___x_2173_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_2174_ = lean_st_ref_get(v___y_2171_);
v_env_2175_ = lean_ctor_get(v___x_2174_, 0);
lean_inc_ref(v_env_2175_);
lean_dec(v___x_2174_);
v___x_2176_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_2177_ = lean_ctor_get(v___x_2176_, 0);
v_asyncMode_2178_ = lean_ctor_get(v_toEnvExtension_2177_, 2);
v___x_2179_ = lean_box(0);
v___x_2180_ = 0;
v___x_2181_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_2173_, v___x_2176_, v_env_2175_, v_asyncMode_2178_, v___x_2179_, v___x_2180_);
v_merged_2182_ = lean_ctor_get(v___x_2181_, 0);
v_isSharedCheck_2190_ = !lean_is_exclusive(v___x_2181_);
if (v_isSharedCheck_2190_ == 0)
{
lean_object* v_unused_2191_; 
v_unused_2191_ = lean_ctor_get(v___x_2181_, 1);
lean_dec(v_unused_2191_);
v___x_2184_ = v___x_2181_;
v_isShared_2185_ = v_isSharedCheck_2190_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_merged_2182_);
lean_dec(v___x_2181_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2190_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 1, v_merged_2182_);
lean_ctor_set(v___x_2184_, 0, v_o_2170_);
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v_o_2170_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_merged_2182_);
v___x_2187_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
lean_object* v___x_2188_; 
v___x_2188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
return v___x_2188_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg___boxed(lean_object* v_o_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v_o_2192_, v___y_2193_);
lean_dec(v___y_2193_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2199_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2196_);
v___x_2200_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v___x_2199_, v___y_2197_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0___boxed(lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v___y_2201_, v___y_2202_);
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
return v_res_2204_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(uint8_t v_suppressElabErrors_2211_, lean_object* v_x_2212_){
_start:
{
if (lean_obj_tag(v_x_2212_) == 1)
{
lean_object* v_pre_2213_; 
v_pre_2213_ = lean_ctor_get(v_x_2212_, 0);
switch(lean_obj_tag(v_pre_2213_))
{
case 1:
{
lean_object* v_pre_2214_; 
v_pre_2214_ = lean_ctor_get(v_pre_2213_, 0);
switch(lean_obj_tag(v_pre_2214_))
{
case 0:
{
lean_object* v_str_2215_; lean_object* v_str_2216_; lean_object* v___x_2217_; uint8_t v___x_2218_; 
v_str_2215_ = lean_ctor_get(v_x_2212_, 1);
v_str_2216_ = lean_ctor_get(v_pre_2213_, 1);
v___x_2217_ = ((lean_object*)(l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_DeprecatedSyntax_Basic_2404873452____hygCtx___hyg_2_));
v___x_2218_ = lean_string_dec_eq(v_str_2216_, v___x_2217_);
if (v___x_2218_ == 0)
{
lean_object* v___x_2219_; uint8_t v___x_2220_; 
v___x_2219_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__0));
v___x_2220_ = lean_string_dec_eq(v_str_2216_, v___x_2219_);
if (v___x_2220_ == 0)
{
return v___x_2220_;
}
else
{
lean_object* v___x_2221_; uint8_t v___x_2222_; 
v___x_2221_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__1));
v___x_2222_ = lean_string_dec_eq(v_str_2215_, v___x_2221_);
if (v___x_2222_ == 0)
{
return v___x_2222_;
}
else
{
return v_suppressElabErrors_2211_;
}
}
}
else
{
lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2223_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__2));
v___x_2224_ = lean_string_dec_eq(v_str_2215_, v___x_2223_);
if (v___x_2224_ == 0)
{
return v___x_2224_;
}
else
{
return v_suppressElabErrors_2211_;
}
}
}
case 1:
{
lean_object* v_pre_2225_; 
v_pre_2225_ = lean_ctor_get(v_pre_2214_, 0);
if (lean_obj_tag(v_pre_2225_) == 0)
{
lean_object* v_str_2226_; lean_object* v_str_2227_; lean_object* v_str_2228_; lean_object* v___x_2229_; uint8_t v___x_2230_; 
v_str_2226_ = lean_ctor_get(v_x_2212_, 1);
v_str_2227_ = lean_ctor_get(v_pre_2213_, 1);
v_str_2228_ = lean_ctor_get(v_pre_2214_, 1);
v___x_2229_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__3));
v___x_2230_ = lean_string_dec_eq(v_str_2228_, v___x_2229_);
if (v___x_2230_ == 0)
{
return v___x_2230_;
}
else
{
lean_object* v___x_2231_; uint8_t v___x_2232_; 
v___x_2231_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__4));
v___x_2232_ = lean_string_dec_eq(v_str_2227_, v___x_2231_);
if (v___x_2232_ == 0)
{
return v___x_2232_;
}
else
{
lean_object* v___x_2233_; uint8_t v___x_2234_; 
v___x_2233_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___closed__5));
v___x_2234_ = lean_string_dec_eq(v_str_2226_, v___x_2233_);
if (v___x_2234_ == 0)
{
return v___x_2234_;
}
else
{
return v_suppressElabErrors_2211_;
}
}
}
}
else
{
uint8_t v___x_2235_; 
v___x_2235_ = 0;
return v___x_2235_;
}
}
default: 
{
uint8_t v___x_2236_; 
v___x_2236_ = 0;
return v___x_2236_;
}
}
}
case 0:
{
lean_object* v_str_2237_; lean_object* v___x_2238_; uint8_t v___x_2239_; 
v_str_2237_ = lean_ctor_get(v_x_2212_, 1);
v___x_2238_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__4___closed__0));
v___x_2239_ = lean_string_dec_eq(v_str_2237_, v___x_2238_);
if (v___x_2239_ == 0)
{
return v___x_2239_;
}
else
{
return v_suppressElabErrors_2211_;
}
}
default: 
{
uint8_t v___x_2240_; 
v___x_2240_ = 0;
return v___x_2240_;
}
}
}
else
{
uint8_t v___x_2241_; 
v___x_2241_ = 0;
return v___x_2241_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed(lean_object* v_suppressElabErrors_2242_, lean_object* v_x_2243_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2244_; uint8_t v_res_2245_; lean_object* v_r_2246_; 
v_suppressElabErrors_boxed_2244_ = lean_unbox(v_suppressElabErrors_2242_);
v_res_2245_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0(v_suppressElabErrors_boxed_2244_, v_x_2243_);
lean_dec(v_x_2243_);
v_r_2246_ = lean_box(v_res_2245_);
return v_r_2246_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(lean_object* v_ref_2247_, lean_object* v_msgData_2248_, uint8_t v_severity_2249_, uint8_t v_isSilent_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v___y_2255_; lean_object* v___y_2256_; uint8_t v___y_2257_; uint8_t v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v_toCold_2262_; lean_object* v___y_2263_; lean_object* v___y_2292_; lean_object* v___y_2293_; uint8_t v___y_2294_; uint8_t v___y_2295_; uint8_t v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2319_; uint8_t v___y_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; uint8_t v___y_2323_; lean_object* v___y_2324_; lean_object* v___y_2325_; uint8_t v___y_2329_; uint8_t v___y_2330_; uint8_t v___x_2340_; uint8_t v___y_2342_; uint8_t v___x_2348_; 
v___x_2340_ = 2;
v___x_2348_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2249_, v___x_2340_);
if (v___x_2348_ == 0)
{
v___y_2342_ = v___x_2348_;
goto v___jp_2341_;
}
else
{
uint8_t v___x_2349_; 
lean_inc_ref(v_msgData_2248_);
v___x_2349_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2248_);
if (v___x_2349_ == 0)
{
v___y_2342_ = v___x_2349_;
goto v___jp_2341_;
}
else
{
lean_object* v___x_2350_; lean_object* v___x_2351_; 
lean_dec_ref(v_msgData_2248_);
v___x_2350_ = lean_box(0);
v___x_2351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2350_);
return v___x_2351_;
}
}
v___jp_2254_:
{
lean_object* v_currNamespace_2264_; lean_object* v_openDecls_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v_env_2270_; lean_object* v_nextMacroScope_2271_; lean_object* v_ngen_2272_; lean_object* v_auxDeclNGen_2273_; lean_object* v_traceState_2274_; lean_object* v_cache_2275_; lean_object* v_recordedDeps_2276_; lean_object* v_messages_2277_; lean_object* v_infoState_2278_; lean_object* v_snapshotTasks_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2290_; 
v_currNamespace_2264_ = lean_ctor_get(v_toCold_2262_, 4);
v_openDecls_2265_ = lean_ctor_get(v_toCold_2262_, 5);
lean_inc(v_openDecls_2265_);
lean_inc(v_currNamespace_2264_);
v___x_2266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2266_, 0, v_currNamespace_2264_);
lean_ctor_set(v___x_2266_, 1, v_openDecls_2265_);
v___x_2267_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2266_);
lean_ctor_set(v___x_2267_, 1, v___y_2259_);
lean_inc_ref(v___y_2260_);
lean_inc_ref(v___y_2261_);
v___x_2268_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2268_, 0, v___y_2261_);
lean_ctor_set(v___x_2268_, 1, v___y_2256_);
lean_ctor_set(v___x_2268_, 2, v___y_2255_);
lean_ctor_set(v___x_2268_, 3, v___y_2260_);
lean_ctor_set(v___x_2268_, 4, v___x_2267_);
lean_ctor_set_uint8(v___x_2268_, sizeof(void*)*5, v___y_2258_);
lean_ctor_set_uint8(v___x_2268_, sizeof(void*)*5 + 1, v___y_2257_);
lean_ctor_set_uint8(v___x_2268_, sizeof(void*)*5 + 2, v_isSilent_2250_);
v___x_2269_ = lean_st_ref_take(v___y_2263_);
v_env_2270_ = lean_ctor_get(v___x_2269_, 0);
v_nextMacroScope_2271_ = lean_ctor_get(v___x_2269_, 1);
v_ngen_2272_ = lean_ctor_get(v___x_2269_, 2);
v_auxDeclNGen_2273_ = lean_ctor_get(v___x_2269_, 3);
v_traceState_2274_ = lean_ctor_get(v___x_2269_, 4);
v_cache_2275_ = lean_ctor_get(v___x_2269_, 5);
v_recordedDeps_2276_ = lean_ctor_get(v___x_2269_, 6);
v_messages_2277_ = lean_ctor_get(v___x_2269_, 7);
v_infoState_2278_ = lean_ctor_get(v___x_2269_, 8);
v_snapshotTasks_2279_ = lean_ctor_get(v___x_2269_, 9);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2269_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2281_ = v___x_2269_;
v_isShared_2282_ = v_isSharedCheck_2290_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_snapshotTasks_2279_);
lean_inc(v_infoState_2278_);
lean_inc(v_messages_2277_);
lean_inc(v_recordedDeps_2276_);
lean_inc(v_cache_2275_);
lean_inc(v_traceState_2274_);
lean_inc(v_auxDeclNGen_2273_);
lean_inc(v_ngen_2272_);
lean_inc(v_nextMacroScope_2271_);
lean_inc(v_env_2270_);
lean_dec(v___x_2269_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2290_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
v___x_2283_ = lean_box(0);
v___x_2284_ = l_Lean_MessageLog_add(v___x_2268_, v_messages_2277_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 7, v___x_2284_);
v___x_2286_ = v___x_2281_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_env_2270_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_nextMacroScope_2271_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v_ngen_2272_);
lean_ctor_set(v_reuseFailAlloc_2289_, 3, v_auxDeclNGen_2273_);
lean_ctor_set(v_reuseFailAlloc_2289_, 4, v_traceState_2274_);
lean_ctor_set(v_reuseFailAlloc_2289_, 5, v_cache_2275_);
lean_ctor_set(v_reuseFailAlloc_2289_, 6, v_recordedDeps_2276_);
lean_ctor_set(v_reuseFailAlloc_2289_, 7, v___x_2284_);
lean_ctor_set(v_reuseFailAlloc_2289_, 8, v_infoState_2278_);
lean_ctor_set(v_reuseFailAlloc_2289_, 9, v_snapshotTasks_2279_);
v___x_2286_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___x_2287_ = lean_st_ref_put(v___y_2263_, v___x_2286_);
v___x_2288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2288_, 0, v___x_2283_);
return v___x_2288_;
}
}
}
v___jp_2291_:
{
lean_object* v_fileName_2300_; lean_object* v_fileMap_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v_a_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2317_; 
v_fileName_2300_ = lean_ctor_get(v___y_2298_, 0);
v_fileMap_2301_ = lean_ctor_get(v___y_2298_, 1);
v___x_2302_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2248_);
v___x_2303_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_ofExcept___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__0_spec__1_spec__2(v___x_2302_, v___y_2251_, v___y_2252_);
v_a_2304_ = lean_ctor_get(v___x_2303_, 0);
v_isSharedCheck_2317_ = !lean_is_exclusive(v___x_2303_);
if (v_isSharedCheck_2317_ == 0)
{
v___x_2306_ = v___x_2303_;
v_isShared_2307_ = v_isSharedCheck_2317_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_a_2304_);
lean_dec(v___x_2303_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2317_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; 
lean_inc_ref_n(v_fileMap_2301_, 2);
v___x_2308_ = l_Lean_FileMap_toPosition(v_fileMap_2301_, v___y_2297_);
lean_dec(v___y_2297_);
v___x_2309_ = l_Lean_FileMap_toPosition(v_fileMap_2301_, v___y_2299_);
lean_dec(v___y_2299_);
v___x_2310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2309_);
v___x_2311_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__0___closed__1));
if (v___y_2296_ == 0)
{
lean_del_object(v___x_2306_);
lean_dec_ref(v___y_2292_);
v___y_2255_ = v___x_2310_;
v___y_2256_ = v___x_2308_;
v___y_2257_ = v___y_2294_;
v___y_2258_ = v___y_2295_;
v___y_2259_ = v_a_2304_;
v___y_2260_ = v___x_2311_;
v___y_2261_ = v_fileName_2300_;
v_toCold_2262_ = v___y_2293_;
v___y_2263_ = v___y_2252_;
goto v___jp_2254_;
}
else
{
uint8_t v___x_2312_; 
lean_inc(v_a_2304_);
v___x_2312_ = l_Lean_MessageData_hasTag(v___y_2292_, v_a_2304_);
if (v___x_2312_ == 0)
{
lean_object* v___x_2313_; lean_object* v___x_2315_; 
lean_dec_ref_known(v___x_2310_, 1);
lean_dec_ref(v___x_2308_);
lean_dec(v_a_2304_);
v___x_2313_ = lean_box(0);
if (v_isShared_2307_ == 0)
{
lean_ctor_set(v___x_2306_, 0, v___x_2313_);
v___x_2315_ = v___x_2306_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v___x_2313_);
v___x_2315_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
return v___x_2315_;
}
}
else
{
lean_del_object(v___x_2306_);
v___y_2255_ = v___x_2310_;
v___y_2256_ = v___x_2308_;
v___y_2257_ = v___y_2294_;
v___y_2258_ = v___y_2295_;
v___y_2259_ = v_a_2304_;
v___y_2260_ = v___x_2311_;
v___y_2261_ = v_fileName_2300_;
v_toCold_2262_ = v___y_2293_;
v___y_2263_ = v___y_2252_;
goto v___jp_2254_;
}
}
}
}
v___jp_2318_:
{
lean_object* v___x_2326_; 
v___x_2326_ = l_Lean_Syntax_getTailPos_x3f(v___y_2324_, v___y_2323_);
lean_dec(v___y_2324_);
if (lean_obj_tag(v___x_2326_) == 0)
{
lean_inc(v___y_2325_);
v___y_2292_ = v___y_2319_;
v___y_2293_ = v___y_2321_;
v___y_2294_ = v___y_2322_;
v___y_2295_ = v___y_2323_;
v___y_2296_ = v___y_2320_;
v___y_2297_ = v___y_2325_;
v___y_2298_ = v___y_2321_;
v___y_2299_ = v___y_2325_;
goto v___jp_2291_;
}
else
{
lean_object* v_val_2327_; 
v_val_2327_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_val_2327_);
lean_dec_ref_known(v___x_2326_, 1);
v___y_2292_ = v___y_2319_;
v___y_2293_ = v___y_2321_;
v___y_2294_ = v___y_2322_;
v___y_2295_ = v___y_2323_;
v___y_2296_ = v___y_2320_;
v___y_2297_ = v___y_2325_;
v___y_2298_ = v___y_2321_;
v___y_2299_ = v_val_2327_;
goto v___jp_2291_;
}
}
v___jp_2328_:
{
lean_object* v_toCold_2331_; lean_object* v_ref_2332_; uint8_t v_suppressElabErrors_2333_; lean_object* v___x_2334_; lean_object* v___f_2335_; lean_object* v_ref_2336_; lean_object* v___x_2337_; 
v_toCold_2331_ = lean_ctor_get(v___y_2251_, 0);
v_ref_2332_ = lean_ctor_get(v___y_2251_, 2);
v_suppressElabErrors_2333_ = lean_ctor_get_uint8(v___y_2251_, sizeof(void*)*3 + 2);
v___x_2334_ = lean_box(v_suppressElabErrors_2333_);
v___f_2335_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2335_, 0, v___x_2334_);
v_ref_2336_ = l_Lean_replaceRef(v_ref_2247_, v_ref_2332_);
v___x_2337_ = l_Lean_Syntax_getPos_x3f(v_ref_2336_, v___y_2329_);
if (lean_obj_tag(v___x_2337_) == 0)
{
lean_object* v___x_2338_; 
v___x_2338_ = lean_unsigned_to_nat(0u);
v___y_2319_ = v___f_2335_;
v___y_2320_ = v_suppressElabErrors_2333_;
v___y_2321_ = v_toCold_2331_;
v___y_2322_ = v___y_2330_;
v___y_2323_ = v___y_2329_;
v___y_2324_ = v_ref_2336_;
v___y_2325_ = v___x_2338_;
goto v___jp_2318_;
}
else
{
lean_object* v_val_2339_; 
v_val_2339_ = lean_ctor_get(v___x_2337_, 0);
lean_inc(v_val_2339_);
lean_dec_ref_known(v___x_2337_, 1);
v___y_2319_ = v___f_2335_;
v___y_2320_ = v_suppressElabErrors_2333_;
v___y_2321_ = v_toCold_2331_;
v___y_2322_ = v___y_2330_;
v___y_2323_ = v___y_2329_;
v___y_2324_ = v_ref_2336_;
v___y_2325_ = v_val_2339_;
goto v___jp_2318_;
}
}
v___jp_2341_:
{
uint8_t v___x_2343_; uint8_t v___x_2344_; 
v___x_2343_ = 1;
v___x_2344_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2249_, v___x_2343_);
if (v___x_2344_ == 0)
{
v___y_2329_ = v___y_2342_;
v___y_2330_ = v_severity_2249_;
goto v___jp_2328_;
}
else
{
lean_object* v___x_2345_; lean_object* v___x_2346_; uint8_t v___x_2347_; 
v___x_2345_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2251_);
v___x_2346_ = l_Lean_warningAsError;
v___x_2347_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConstCheck___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_evalReplacementUnsafe_spec__0_spec__1_spec__3(v___x_2345_, v___x_2346_);
lean_dec_ref(v___x_2345_);
if (v___x_2347_ == 0)
{
v___y_2329_ = v___y_2342_;
v___y_2330_ = v_severity_2249_;
goto v___jp_2328_;
}
else
{
v___y_2329_ = v___y_2342_;
v___y_2330_ = v___x_2340_;
goto v___jp_2328_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3___boxed(lean_object* v_ref_2352_, lean_object* v_msgData_2353_, lean_object* v_severity_2354_, lean_object* v_isSilent_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_){
_start:
{
uint8_t v_severity_boxed_2359_; uint8_t v_isSilent_boxed_2360_; lean_object* v_res_2361_; 
v_severity_boxed_2359_ = lean_unbox(v_severity_2354_);
v_isSilent_boxed_2360_ = lean_unbox(v_isSilent_2355_);
v_res_2361_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(v_ref_2352_, v_msgData_2353_, v_severity_boxed_2359_, v_isSilent_boxed_2360_, v___y_2356_, v___y_2357_);
lean_dec(v___y_2357_);
lean_dec_ref(v___y_2356_);
lean_dec(v_ref_2352_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(lean_object* v_ref_2362_, lean_object* v_msgData_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
uint8_t v___x_2367_; uint8_t v___x_2368_; lean_object* v___x_2369_; 
v___x_2367_ = 1;
v___x_2368_ = 0;
v___x_2369_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2_spec__3(v_ref_2362_, v_msgData_2363_, v___x_2367_, v___x_2368_, v___y_2364_, v___y_2365_);
return v___x_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2___boxed(lean_object* v_ref_2370_, lean_object* v_msgData_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_){
_start:
{
lean_object* v_res_2375_; 
v_res_2375_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(v_ref_2370_, v_msgData_2371_, v___y_2372_, v___y_2373_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v_ref_2370_);
return v_res_2375_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1(void){
_start:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; 
v___x_2377_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__0));
v___x_2378_ = l_Lean_stringToMessageData(v___x_2377_);
return v___x_2378_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3(void){
_start:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2380_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__2));
v___x_2381_ = l_Lean_stringToMessageData(v___x_2380_);
return v___x_2381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(lean_object* v_linterOption_2382_, lean_object* v_stx_2383_, lean_object* v_msg_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_){
_start:
{
lean_object* v_name_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2406_; 
v_name_2388_ = lean_ctor_get(v_linterOption_2382_, 0);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_linterOption_2382_);
if (v_isSharedCheck_2406_ == 0)
{
lean_object* v_unused_2407_; 
v_unused_2407_ = lean_ctor_get(v_linterOption_2382_, 1);
lean_dec(v_unused_2407_);
v___x_2390_ = v_linterOption_2382_;
v_isShared_2391_ = v_isSharedCheck_2406_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_name_2388_);
lean_dec(v_linterOption_2382_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2406_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2395_; 
v___x_2392_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1, &l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__1);
lean_inc(v_name_2388_);
v___x_2393_ = l_Lean_MessageData_ofName(v_name_2388_);
if (v_isShared_2391_ == 0)
{
lean_ctor_set_tag(v___x_2390_, 7);
lean_ctor_set(v___x_2390_, 1, v___x_2393_);
lean_ctor_set(v___x_2390_, 0, v___x_2392_);
v___x_2395_ = v___x_2390_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2392_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v___x_2393_);
v___x_2395_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v_disable_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2396_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3, &l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___closed__3);
v___x_2397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2395_);
lean_ctor_set(v___x_2397_, 1, v___x_2396_);
v_disable_2398_ = l_Lean_MessageData_note(v___x_2397_);
v___x_2399_ = l_Lean_Linter_linterMessageTag;
v___x_2400_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2400_, 0, v_msg_2384_);
lean_ctor_set(v___x_2400_, 1, v_disable_2398_);
v___x_2401_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2399_);
lean_ctor_set(v___x_2401_, 1, v___x_2400_);
v___x_2402_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2402_, 0, v_name_2388_);
lean_ctor_set(v___x_2402_, 1, v___x_2401_);
lean_inc(v_stx_2383_);
v___x_2403_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_2403_, 0, v_stx_2383_);
lean_ctor_set(v___x_2403_, 1, v___x_2402_);
v___x_2404_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1_spec__2(v_stx_2383_, v___x_2403_, v___y_2385_, v___y_2386_);
lean_dec(v_stx_2383_);
return v___x_2404_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1___boxed(lean_object* v_linterOption_2408_, lean_object* v_stx_2409_, lean_object* v_msg_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_){
_start:
{
lean_object* v_res_2414_; 
v_res_2414_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v_linterOption_2408_, v_stx_2409_, v_msg_2410_, v___y_2411_, v___y_2412_);
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
return v_res_2414_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1(void){
_start:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2416_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__0));
v___x_2417_ = l_Lean_stringToMessageData(v___x_2416_);
return v___x_2417_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3(void){
_start:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2419_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__2));
v___x_2420_ = l_Lean_stringToMessageData(v___x_2419_);
return v___x_2420_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5(void){
_start:
{
lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2422_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__4));
v___x_2423_ = l_Lean_stringToMessageData(v___x_2422_);
return v___x_2423_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__7(void){
_start:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; 
v___x_2425_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__6));
v___x_2426_ = l_Lean_stringToMessageData(v___x_2425_);
return v___x_2426_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9(void){
_start:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; 
v___x_2428_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__8));
v___x_2429_ = l_Lean_stringToMessageData(v___x_2428_);
return v___x_2429_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__11(void){
_start:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2431_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__10));
v___x_2432_ = l_Lean_stringToMessageData(v___x_2431_);
return v___x_2432_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__13(void){
_start:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2434_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__12));
v___x_2435_ = l_Lean_stringToMessageData(v___x_2434_);
return v___x_2435_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedSyntax___closed__15(void){
_start:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; 
v___x_2437_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedSyntax___closed__14));
v___x_2438_ = l_Lean_stringToMessageData(v___x_2437_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax(lean_object* v_stx_2439_, lean_object* v_macroStack_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_){
_start:
{
lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v_env_2446_; lean_object* v___x_2447_; lean_object* v_toEnvExtension_2448_; lean_object* v_asyncMode_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
v___x_2444_ = lean_box(1);
v___x_2445_ = lean_st_ref_get(v_a_2442_);
v_env_2446_ = lean_ctor_get(v___x_2445_, 0);
lean_inc_ref(v_env_2446_);
lean_dec(v___x_2445_);
v___x_2447_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_2448_ = lean_ctor_get(v___x_2447_, 0);
v_asyncMode_2449_ = lean_ctor_get(v_toEnvExtension_2448_, 2);
lean_inc(v_stx_2439_);
v___x_2450_ = l_Lean_Syntax_getKind(v_stx_2439_);
v___x_2451_ = lean_box(0);
v___x_2452_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_2444_, v___x_2447_, v_env_2446_, v_asyncMode_2449_, v___x_2451_);
v___x_2453_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2452_, v___x_2450_);
lean_dec(v___x_2452_);
if (lean_obj_tag(v___x_2453_) == 1)
{
lean_object* v_val_2454_; lean_object* v___x_2455_; lean_object* v_a_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2599_; 
v_val_2454_ = lean_ctor_get(v___x_2453_, 0);
lean_inc(v_val_2454_);
lean_dec_ref_known(v___x_2453_, 1);
v___x_2455_ = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v_a_2441_, v_a_2442_);
v_a_2456_ = lean_ctor_get(v___x_2455_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2458_ = v___x_2455_;
v_isShared_2459_ = v_isSharedCheck_2599_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_a_2456_);
lean_dec(v___x_2455_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2599_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2460_ = l_Lean_Linter_linter_deprecated_syntax;
v___x_2461_ = l_Lean_Linter_getLinterValue(v___x_2460_, v_a_2456_);
lean_dec(v_a_2456_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; lean_object* v___x_2464_; 
lean_dec(v_val_2454_);
lean_dec(v___x_2450_);
lean_dec(v_macroStack_2440_);
lean_dec(v_stx_2439_);
v___x_2462_ = lean_box(0);
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 0, v___x_2462_);
v___x_2464_ = v___x_2458_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v___x_2462_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
else
{
lean_object* v___x_2466_; 
lean_del_object(v___x_2458_);
v___x_2466_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_stx_2439_, v_a_2441_);
if (lean_obj_tag(v___x_2466_) == 0)
{
lean_object* v_a_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2590_; 
v_a_2467_ = lean_ctor_get(v___x_2466_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v___x_2466_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2469_ = v___x_2466_;
v_isShared_2470_ = v_isSharedCheck_2590_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_a_2467_);
lean_dec(v___x_2466_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2590_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
uint8_t v___x_2471_; 
v___x_2471_ = lean_unbox(v_a_2467_);
lean_dec(v_a_2467_);
if (v___x_2471_ == 0)
{
lean_object* v___x_2472_; lean_object* v___x_2474_; 
lean_dec(v_val_2454_);
lean_dec(v___x_2450_);
lean_dec(v_macroStack_2440_);
lean_dec(v_stx_2439_);
v___x_2472_ = lean_box(0);
if (v_isShared_2470_ == 0)
{
lean_ctor_set(v___x_2469_, 0, v___x_2472_);
v___x_2474_ = v___x_2469_;
goto v_reusejp_2473_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v___x_2472_);
v___x_2474_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2473_;
}
v_reusejp_2473_:
{
return v___x_2474_;
}
}
else
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
lean_del_object(v___x_2469_);
v___x_2476_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(v_val_2454_);
v___x_2477_ = l_Lean_Syntax_getHeadInfo(v_stx_2439_);
if (lean_obj_tag(v___x_2477_) == 0)
{
lean_object* v___x_2478_; 
lean_dec_ref_known(v___x_2477_, 4);
lean_dec(v_macroStack_2440_);
lean_inc(v_stx_2439_);
v___x_2478_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2439_, v_a_2441_, v_a_2442_);
if (lean_obj_tag(v___x_2478_) == 0)
{
lean_object* v_a_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; 
v_a_2479_ = lean_ctor_get(v___x_2478_, 0);
lean_inc(v_a_2479_);
lean_dec_ref_known(v___x_2478_, 1);
v___x_2480_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1);
v___x_2481_ = l_Lean_MessageData_ofName(v___x_2450_);
v___x_2482_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2480_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
v___x_2483_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__3, &l_Lean_Elab_checkDeprecatedSyntax___closed__3_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3);
v___x_2484_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2484_, 0, v___x_2482_);
lean_ctor_set(v___x_2484_, 1, v___x_2483_);
v___x_2485_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2484_);
lean_ctor_set(v___x_2485_, 1, v___x_2476_);
v___x_2486_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2486_, 0, v___x_2485_);
lean_ctor_set(v___x_2486_, 1, v_a_2479_);
v___x_2487_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2460_, v_stx_2439_, v___x_2486_, v_a_2441_, v_a_2442_);
if (lean_obj_tag(v___x_2487_) == 0)
{
lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2495_; 
v_isSharedCheck_2495_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2495_ == 0)
{
lean_object* v_unused_2496_; 
v_unused_2496_ = lean_ctor_get(v___x_2487_, 0);
lean_dec(v_unused_2496_);
v___x_2489_ = v___x_2487_;
v_isShared_2490_ = v_isSharedCheck_2495_;
goto v_resetjp_2488_;
}
else
{
lean_dec(v___x_2487_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2495_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v___x_2491_; lean_object* v___x_2493_; 
v___x_2491_ = lean_box(0);
if (v_isShared_2490_ == 0)
{
lean_ctor_set(v___x_2489_, 0, v___x_2491_);
v___x_2493_ = v___x_2489_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v___x_2491_);
v___x_2493_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
return v___x_2493_;
}
}
}
else
{
return v___x_2487_;
}
}
else
{
lean_object* v_a_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2504_; 
lean_dec_ref(v___x_2476_);
lean_dec(v___x_2450_);
lean_dec(v_stx_2439_);
v_a_2497_ = lean_ctor_get(v___x_2478_, 0);
v_isSharedCheck_2504_ = !lean_is_exclusive(v___x_2478_);
if (v_isSharedCheck_2504_ == 0)
{
v___x_2499_ = v___x_2478_;
v_isShared_2500_ = v_isSharedCheck_2504_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_a_2497_);
lean_dec(v___x_2478_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2504_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2502_; 
if (v_isShared_2500_ == 0)
{
v___x_2502_ = v___x_2499_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v_a_2497_);
v___x_2502_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
return v___x_2502_;
}
}
}
}
else
{
lean_dec(v___x_2477_);
if (lean_obj_tag(v_macroStack_2440_) == 0)
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v___x_2505_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__1);
v___x_2506_ = l_Lean_MessageData_ofName(v___x_2450_);
v___x_2507_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2505_);
lean_ctor_set(v___x_2507_, 1, v___x_2506_);
v___x_2508_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__3, &l_Lean_Elab_checkDeprecatedSyntax___closed__3_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__3);
v___x_2509_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2507_);
lean_ctor_set(v___x_2509_, 1, v___x_2508_);
v___x_2510_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2509_);
lean_ctor_set(v___x_2510_, 1, v___x_2476_);
v___x_2511_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2460_, v_stx_2439_, v___x_2510_, v_a_2441_, v_a_2442_);
return v___x_2511_;
}
else
{
lean_object* v_head_2512_; lean_object* v_tail_2513_; lean_object* v___x_2515_; uint8_t v_isShared_2516_; uint8_t v_isSharedCheck_2589_; 
lean_dec(v_stx_2439_);
v_head_2512_ = lean_ctor_get(v_macroStack_2440_, 0);
v_tail_2513_ = lean_ctor_get(v_macroStack_2440_, 1);
v_isSharedCheck_2589_ = !lean_is_exclusive(v_macroStack_2440_);
if (v_isSharedCheck_2589_ == 0)
{
v___x_2515_ = v_macroStack_2440_;
v_isShared_2516_ = v_isSharedCheck_2589_;
goto v_resetjp_2514_;
}
else
{
lean_inc(v_tail_2513_);
lean_inc(v_head_2512_);
lean_dec(v_macroStack_2440_);
v___x_2515_ = lean_box(0);
v_isShared_2516_ = v_isSharedCheck_2589_;
goto v_resetjp_2514_;
}
v_resetjp_2514_:
{
if (lean_obj_tag(v_tail_2513_) == 0)
{
lean_object* v_before_2517_; lean_object* v___x_2519_; uint8_t v_isShared_2520_; uint8_t v_isSharedCheck_2537_; 
v_before_2517_ = lean_ctor_get(v_head_2512_, 0);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_head_2512_);
if (v_isSharedCheck_2537_ == 0)
{
lean_object* v_unused_2538_; 
v_unused_2538_ = lean_ctor_get(v_head_2512_, 1);
lean_dec(v_unused_2538_);
v___x_2519_ = v_head_2512_;
v_isShared_2520_ = v_isSharedCheck_2537_;
goto v_resetjp_2518_;
}
else
{
lean_inc(v_before_2517_);
lean_dec(v_head_2512_);
v___x_2519_ = lean_box(0);
v_isShared_2520_ = v_isSharedCheck_2537_;
goto v_resetjp_2518_;
}
v_resetjp_2518_:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2525_; 
v___x_2521_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__5, &l_Lean_Elab_checkDeprecatedSyntax___closed__5_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5);
lean_inc(v_before_2517_);
v___x_2522_ = l_Lean_Syntax_getKind(v_before_2517_);
v___x_2523_ = l_Lean_MessageData_ofName(v___x_2522_);
if (v_isShared_2520_ == 0)
{
lean_ctor_set_tag(v___x_2519_, 7);
lean_ctor_set(v___x_2519_, 1, v___x_2523_);
lean_ctor_set(v___x_2519_, 0, v___x_2521_);
v___x_2525_ = v___x_2519_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2523_);
v___x_2525_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
lean_object* v___x_2526_; lean_object* v___x_2528_; 
v___x_2526_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__7, &l_Lean_Elab_checkDeprecatedSyntax___closed__7_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__7);
if (v_isShared_2516_ == 0)
{
lean_ctor_set_tag(v___x_2515_, 7);
lean_ctor_set(v___x_2515_, 1, v___x_2526_);
lean_ctor_set(v___x_2515_, 0, v___x_2525_);
v___x_2528_ = v___x_2515_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v___x_2525_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v___x_2526_);
v___x_2528_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2529_ = l_Lean_MessageData_ofName(v___x_2450_);
v___x_2530_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2528_);
lean_ctor_set(v___x_2530_, 1, v___x_2529_);
v___x_2531_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
v___x_2532_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2530_);
lean_ctor_set(v___x_2532_, 1, v___x_2531_);
v___x_2533_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
lean_ctor_set(v___x_2533_, 1, v___x_2476_);
v___x_2534_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2460_, v_before_2517_, v___x_2533_, v_a_2441_, v_a_2442_);
return v___x_2534_;
}
}
}
}
else
{
lean_object* v_head_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2587_; 
v_head_2539_ = lean_ctor_get(v_tail_2513_, 0);
v_isSharedCheck_2587_ = !lean_is_exclusive(v_tail_2513_);
if (v_isSharedCheck_2587_ == 0)
{
lean_object* v_unused_2588_; 
v_unused_2588_ = lean_ctor_get(v_tail_2513_, 1);
lean_dec(v_unused_2588_);
v___x_2541_ = v_tail_2513_;
v_isShared_2542_ = v_isSharedCheck_2587_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_head_2539_);
lean_dec(v_tail_2513_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2587_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v_before_2543_; lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2585_; 
v_before_2543_ = lean_ctor_get(v_head_2512_, 0);
v_isSharedCheck_2585_ = !lean_is_exclusive(v_head_2512_);
if (v_isSharedCheck_2585_ == 0)
{
lean_object* v_unused_2586_; 
v_unused_2586_ = lean_ctor_get(v_head_2512_, 1);
lean_dec(v_unused_2586_);
v___x_2545_ = v_head_2512_;
v_isShared_2546_ = v_isSharedCheck_2585_;
goto v_resetjp_2544_;
}
else
{
lean_inc(v_before_2543_);
lean_dec(v_head_2512_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2585_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v_before_2547_; lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2583_; 
v_before_2547_ = lean_ctor_get(v_head_2539_, 0);
v_isSharedCheck_2583_ = !lean_is_exclusive(v_head_2539_);
if (v_isSharedCheck_2583_ == 0)
{
lean_object* v_unused_2584_; 
v_unused_2584_ = lean_ctor_get(v_head_2539_, 1);
lean_dec(v_unused_2584_);
v___x_2549_ = v_head_2539_;
v_isShared_2550_ = v_isSharedCheck_2583_;
goto v_resetjp_2548_;
}
else
{
lean_inc(v_before_2547_);
lean_dec(v_head_2539_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2583_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___y_2554_; uint8_t v___x_2576_; 
v___x_2551_ = l_Lean_Syntax_getKind(v_before_2547_);
lean_inc(v_before_2543_);
v___x_2552_ = l_Lean_Syntax_getKind(v_before_2543_);
v___x_2576_ = lean_name_eq(v___x_2551_, v___x_2552_);
if (v___x_2576_ == 0)
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2577_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__13, &l_Lean_Elab_checkDeprecatedSyntax___closed__13_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__13);
v___x_2578_ = l_Lean_MessageData_ofName(v___x_2551_);
v___x_2579_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2577_);
lean_ctor_set(v___x_2579_, 1, v___x_2578_);
v___x_2580_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__15, &l_Lean_Elab_checkDeprecatedSyntax___closed__15_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__15);
v___x_2581_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2579_);
lean_ctor_set(v___x_2581_, 1, v___x_2580_);
v___y_2554_ = v___x_2581_;
goto v___jp_2553_;
}
else
{
lean_object* v___x_2582_; 
lean_dec(v___x_2551_);
v___x_2582_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00__private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint_spec__0_spec__2_spec__3___closed__9);
v___y_2554_ = v___x_2582_;
goto v___jp_2553_;
}
v___jp_2553_:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2558_; 
v___x_2555_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__5, &l_Lean_Elab_checkDeprecatedSyntax___closed__5_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__5);
v___x_2556_ = l_Lean_MessageData_ofName(v___x_2552_);
if (v_isShared_2550_ == 0)
{
lean_ctor_set_tag(v___x_2549_, 7);
lean_ctor_set(v___x_2549_, 1, v___x_2556_);
lean_ctor_set(v___x_2549_, 0, v___x_2555_);
v___x_2558_ = v___x_2549_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v___x_2555_);
lean_ctor_set(v_reuseFailAlloc_2575_, 1, v___x_2556_);
v___x_2558_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
lean_object* v___x_2559_; lean_object* v___x_2561_; 
v___x_2559_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
if (v_isShared_2542_ == 0)
{
lean_ctor_set_tag(v___x_2541_, 7);
lean_ctor_set(v___x_2541_, 1, v___x_2559_);
lean_ctor_set(v___x_2541_, 0, v___x_2558_);
v___x_2561_ = v___x_2541_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v___x_2558_);
lean_ctor_set(v_reuseFailAlloc_2574_, 1, v___x_2559_);
v___x_2561_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
lean_object* v___x_2563_; 
if (v_isShared_2546_ == 0)
{
lean_ctor_set_tag(v___x_2545_, 7);
lean_ctor_set(v___x_2545_, 1, v___y_2554_);
lean_ctor_set(v___x_2545_, 0, v___x_2561_);
v___x_2563_ = v___x_2545_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2573_; 
v_reuseFailAlloc_2573_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2573_, 0, v___x_2561_);
lean_ctor_set(v_reuseFailAlloc_2573_, 1, v___y_2554_);
v___x_2563_ = v_reuseFailAlloc_2573_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
lean_object* v___x_2564_; lean_object* v___x_2566_; 
v___x_2564_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__11, &l_Lean_Elab_checkDeprecatedSyntax___closed__11_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__11);
if (v_isShared_2516_ == 0)
{
lean_ctor_set_tag(v___x_2515_, 7);
lean_ctor_set(v___x_2515_, 1, v___x_2564_);
lean_ctor_set(v___x_2515_, 0, v___x_2563_);
v___x_2566_ = v___x_2515_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2563_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v___x_2564_);
v___x_2566_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2567_ = l_Lean_MessageData_ofName(v___x_2450_);
v___x_2568_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2568_, 0, v___x_2566_);
lean_ctor_set(v___x_2568_, 1, v___x_2567_);
v___x_2569_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2569_, 0, v___x_2568_);
lean_ctor_set(v___x_2569_, 1, v___x_2559_);
v___x_2570_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2569_);
lean_ctor_set(v___x_2570_, 1, v___x_2476_);
v___x_2571_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2460_, v_before_2543_, v___x_2570_, v_a_2441_, v_a_2442_);
return v___x_2571_;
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
lean_object* v_a_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2598_; 
lean_dec(v_val_2454_);
lean_dec(v___x_2450_);
lean_dec(v_macroStack_2440_);
lean_dec(v_stx_2439_);
v_a_2591_ = lean_ctor_get(v___x_2466_, 0);
v_isSharedCheck_2598_ = !lean_is_exclusive(v___x_2466_);
if (v_isSharedCheck_2598_ == 0)
{
v___x_2593_ = v___x_2466_;
v_isShared_2594_ = v_isSharedCheck_2598_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_a_2591_);
lean_dec(v___x_2466_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2598_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___x_2596_; 
if (v_isShared_2594_ == 0)
{
v___x_2596_ = v___x_2593_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v_a_2591_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
}
}
}
}
else
{
lean_object* v___x_2600_; lean_object* v___x_2601_; 
lean_dec(v___x_2453_);
lean_dec(v___x_2450_);
lean_dec(v_macroStack_2440_);
lean_dec(v_stx_2439_);
v___x_2600_ = lean_box(0);
v___x_2601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2601_, 0, v___x_2600_);
return v___x_2601_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedSyntax___boxed(lean_object* v_stx_2602_, lean_object* v_macroStack_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l_Lean_Elab_checkDeprecatedSyntax(v_stx_2602_, v_macroStack_2603_, v_a_2604_, v_a_2605_);
lean_dec(v_a_2605_);
lean_dec_ref(v_a_2604_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(lean_object* v_o_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_){
_start:
{
lean_object* v___x_2612_; 
v___x_2612_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___redArg(v_o_2608_, v___y_2610_);
return v___x_2612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0___boxed(lean_object* v_o_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_){
_start:
{
lean_object* v_res_2617_; 
v_res_2617_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0_spec__0(v_o_2613_, v___y_2614_, v___y_2615_);
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
return v_res_2617_;
}
}
static lean_object* _init_l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1(void){
_start:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2619_ = ((lean_object*)(l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__0));
v___x_2620_ = l_Lean_stringToMessageData(v___x_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax(lean_object* v_stx_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v_env_2627_; lean_object* v___x_2628_; lean_object* v_toEnvExtension_2629_; lean_object* v_asyncMode_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; 
v___x_2625_ = lean_box(1);
v___x_2626_ = lean_st_ref_get(v_a_2623_);
v_env_2627_ = lean_ctor_get(v___x_2626_, 0);
lean_inc_ref(v_env_2627_);
lean_dec(v___x_2626_);
v___x_2628_ = l_Lean_Elab_deprecatedSyntaxExt;
v_toEnvExtension_2629_ = lean_ctor_get(v___x_2628_, 0);
v_asyncMode_2630_ = lean_ctor_get(v_toEnvExtension_2629_, 2);
v___x_2631_ = lean_box(0);
v___x_2632_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_2625_, v___x_2628_, v_env_2627_, v_asyncMode_2630_, v___x_2631_);
lean_inc(v_stx_2621_);
v___x_2633_ = l_Lean_Syntax_getKind(v_stx_2621_);
v___x_2634_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2632_, v___x_2633_);
lean_dec(v___x_2632_);
if (lean_obj_tag(v___x_2634_) == 1)
{
lean_object* v_val_2635_; lean_object* v___x_2637_; uint8_t v_isShared_2638_; uint8_t v_isSharedCheck_2694_; 
v_val_2635_ = lean_ctor_get(v___x_2634_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v___x_2634_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2637_ = v___x_2634_;
v_isShared_2638_ = v_isSharedCheck_2694_;
goto v_resetjp_2636_;
}
else
{
lean_inc(v_val_2635_);
lean_dec(v___x_2634_);
v___x_2637_ = lean_box(0);
v_isShared_2638_ = v_isSharedCheck_2694_;
goto v_resetjp_2636_;
}
v_resetjp_2636_:
{
lean_object* v___x_2639_; 
v___x_2639_ = l_Lean_Syntax_getHeadInfo(v_stx_2621_);
if (lean_obj_tag(v___x_2639_) == 1)
{
lean_object* v___x_2640_; lean_object* v___x_2642_; 
lean_dec_ref_known(v___x_2639_, 2);
lean_dec(v_val_2635_);
lean_dec(v___x_2633_);
lean_dec(v_stx_2621_);
v___x_2640_ = lean_box(0);
if (v_isShared_2638_ == 0)
{
lean_ctor_set_tag(v___x_2637_, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2640_);
v___x_2642_ = v___x_2637_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v___x_2640_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
}
}
else
{
lean_object* v___x_2644_; lean_object* v_a_2645_; lean_object* v___x_2647_; uint8_t v_isShared_2648_; uint8_t v_isSharedCheck_2693_; 
lean_dec(v___x_2639_);
lean_del_object(v___x_2637_);
v___x_2644_ = l_Lean_Linter_getLinterOptions___at___00Lean_Elab_checkDeprecatedSyntax_spec__0(v_a_2622_, v_a_2623_);
v_a_2645_ = lean_ctor_get(v___x_2644_, 0);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2647_ = v___x_2644_;
v_isShared_2648_ = v_isSharedCheck_2693_;
goto v_resetjp_2646_;
}
else
{
lean_inc(v_a_2645_);
lean_dec(v___x_2644_);
v___x_2647_ = lean_box(0);
v_isShared_2648_ = v_isSharedCheck_2693_;
goto v_resetjp_2646_;
}
v_resetjp_2646_:
{
lean_object* v___x_2649_; uint8_t v___x_2650_; 
v___x_2649_ = l_Lean_Linter_linter_deprecated_syntax;
v___x_2650_ = l_Lean_Linter_getLinterValue(v___x_2649_, v_a_2645_);
lean_dec(v_a_2645_);
if (v___x_2650_ == 0)
{
lean_object* v___x_2651_; lean_object* v___x_2653_; 
lean_dec(v_val_2635_);
lean_dec(v___x_2633_);
lean_dec(v_stx_2621_);
v___x_2651_ = lean_box(0);
if (v_isShared_2648_ == 0)
{
lean_ctor_set(v___x_2647_, 0, v___x_2651_);
v___x_2653_ = v___x_2647_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2651_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
else
{
lean_object* v___x_2655_; 
lean_del_object(v___x_2647_);
v___x_2655_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_stx_2621_, v_a_2622_);
if (lean_obj_tag(v___x_2655_) == 0)
{
lean_object* v_a_2656_; lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2684_; 
v_a_2656_ = lean_ctor_get(v___x_2655_, 0);
v_isSharedCheck_2684_ = !lean_is_exclusive(v___x_2655_);
if (v_isSharedCheck_2684_ == 0)
{
v___x_2658_ = v___x_2655_;
v_isShared_2659_ = v_isSharedCheck_2684_;
goto v_resetjp_2657_;
}
else
{
lean_inc(v_a_2656_);
lean_dec(v___x_2655_);
v___x_2658_ = lean_box(0);
v_isShared_2659_ = v_isSharedCheck_2684_;
goto v_resetjp_2657_;
}
v_resetjp_2657_:
{
uint8_t v___x_2660_; 
v___x_2660_ = lean_unbox(v_a_2656_);
lean_dec(v_a_2656_);
if (v___x_2660_ == 0)
{
lean_object* v___x_2661_; lean_object* v___x_2663_; 
lean_dec(v_val_2635_);
lean_dec(v___x_2633_);
lean_dec(v_stx_2621_);
v___x_2661_ = lean_box(0);
if (v_isShared_2659_ == 0)
{
lean_ctor_set(v___x_2658_, 0, v___x_2661_);
v___x_2663_ = v___x_2658_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v___x_2661_);
v___x_2663_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
return v___x_2663_;
}
}
else
{
lean_object* v___x_2665_; 
lean_del_object(v___x_2658_);
lean_inc(v_stx_2621_);
v___x_2665_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_mkReplacementHint(v_stx_2621_, v_a_2622_, v_a_2623_);
if (lean_obj_tag(v___x_2665_) == 0)
{
lean_object* v_a_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; 
v_a_2666_ = lean_ctor_get(v___x_2665_, 0);
lean_inc(v_a_2666_);
lean_dec_ref_known(v___x_2665_, 1);
v___x_2667_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1, &l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1_once, _init_l_Lean_Elab_checkDeprecatedQuotedSyntax___closed__1);
v___x_2668_ = l_Lean_MessageData_ofName(v___x_2633_);
v___x_2669_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2669_, 0, v___x_2667_);
lean_ctor_set(v___x_2669_, 1, v___x_2668_);
v___x_2670_ = lean_obj_once(&l_Lean_Elab_checkDeprecatedSyntax___closed__9, &l_Lean_Elab_checkDeprecatedSyntax___closed__9_once, _init_l_Lean_Elab_checkDeprecatedSyntax___closed__9);
v___x_2671_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2671_, 0, v___x_2669_);
lean_ctor_set(v___x_2671_, 1, v___x_2670_);
v___x_2672_ = l___private_Lean_Elab_DeprecatedSyntax_Basic_0__Lean_Elab_SyntaxDeprecationEntry_textSuffix(v_val_2635_);
v___x_2673_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2671_);
lean_ctor_set(v___x_2673_, 1, v___x_2672_);
v___x_2674_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2673_);
lean_ctor_set(v___x_2674_, 1, v_a_2666_);
v___x_2675_ = l_Lean_Linter_logLint___at___00Lean_Elab_checkDeprecatedSyntax_spec__1(v___x_2649_, v_stx_2621_, v___x_2674_, v_a_2622_, v_a_2623_);
return v___x_2675_;
}
else
{
lean_object* v_a_2676_; lean_object* v___x_2678_; uint8_t v_isShared_2679_; uint8_t v_isSharedCheck_2683_; 
lean_dec(v_val_2635_);
lean_dec(v___x_2633_);
lean_dec(v_stx_2621_);
v_a_2676_ = lean_ctor_get(v___x_2665_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v___x_2665_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2678_ = v___x_2665_;
v_isShared_2679_ = v_isSharedCheck_2683_;
goto v_resetjp_2677_;
}
else
{
lean_inc(v_a_2676_);
lean_dec(v___x_2665_);
v___x_2678_ = lean_box(0);
v_isShared_2679_ = v_isSharedCheck_2683_;
goto v_resetjp_2677_;
}
v_resetjp_2677_:
{
lean_object* v___x_2681_; 
if (v_isShared_2679_ == 0)
{
v___x_2681_ = v___x_2678_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_a_2676_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
}
}
else
{
lean_object* v_a_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2692_; 
lean_dec(v_val_2635_);
lean_dec(v___x_2633_);
lean_dec(v_stx_2621_);
v_a_2685_ = lean_ctor_get(v___x_2655_, 0);
v_isSharedCheck_2692_ = !lean_is_exclusive(v___x_2655_);
if (v_isSharedCheck_2692_ == 0)
{
v___x_2687_ = v___x_2655_;
v_isShared_2688_ = v_isSharedCheck_2692_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_a_2685_);
lean_dec(v___x_2655_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2692_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v___x_2690_; 
if (v_isShared_2688_ == 0)
{
v___x_2690_ = v___x_2687_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_a_2685_);
v___x_2690_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
return v___x_2690_;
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
lean_object* v___x_2695_; lean_object* v___x_2696_; 
lean_dec(v___x_2634_);
lean_dec(v___x_2633_);
lean_dec(v_stx_2621_);
v___x_2695_ = lean_box(0);
v___x_2696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2695_);
return v___x_2696_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_checkDeprecatedQuotedSyntax___boxed(lean_object* v_stx_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_){
_start:
{
lean_object* v_res_2701_; 
v_res_2701_ = l_Lean_Elab_checkDeprecatedQuotedSyntax(v_stx_2697_, v_a_2698_, v_a_2699_);
lean_dec(v_a_2699_);
lean_dec_ref(v_a_2698_);
return v_res_2701_;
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
