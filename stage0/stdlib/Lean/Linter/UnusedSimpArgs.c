// Lean compiler output
// Module: Lean.Linter.UnusedSimpArgs
// Imports: public import Lean.Elab.Command public import Lean.Elab.Tactic.Simp public import Lean.Linter.Util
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_linter_unusedSimpArgs;
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Elab_Tactic_getSimpParams(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_setSimpParams(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Elab_Command_liftCoreM___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
extern lean_object* l_Lean_Elab_Tactic_instImpl_00___x40_Lean_Elab_Tactic_Simp_2597418670____hygCtx___hyg_9_;
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__0 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__0_value;
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__1 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__1_value;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "This simp argument is unused:"};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__2 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__2_value;
static lean_once_cell_t l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3;
static const lean_array_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__4 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__4_value;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Omit it from the simp argument list."};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__5 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__5_value;
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__5_value)}};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__6 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__6_value;
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__6_value)}};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__7 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__7_value;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8_value;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__9 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__9_value;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpLemma"};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__10 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__10_value;
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__10_value),LEAN_SCALAR_PTR_LITERAL(38, 215, 101, 250, 181, 108, 118, 102)}};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11_value;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 260, .m_capacity = 260, .m_length = 255, .m_data = "Simp arguments with `←` have the additional effect of removing the other direction from the simp set, even if the simp argument itself is unused. If the hint above does not work, try replacing `←` with `-` to only get that effect and silence this warning."};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__12 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__12_value;
static lean_once_cell_t l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13;
static lean_once_cell_t l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Index "};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__15 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__15_value;
static lean_once_cell_t l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16;
static const lean_string_object l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = " out of bounds for simp arguments of "};
static const lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__17 = (const lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__17_value;
static lean_once_cell_t l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18;
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_unusedSimpArgs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Simp argument mask size mismatch: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " vs. "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "simpAll"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(5, 49, 55, 92, 153, 191, 153, 249)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__9_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM'.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3;
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Linter_unusedSimpArgs___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___closed__0;
static lean_once_cell_t l_Lean_Linter_unusedSimpArgs___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_unusedSimpArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_unusedSimpArgs___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_unusedSimpArgs___closed__0 = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__0_value;
static const lean_closure_object l_Lean_Linter_unusedSimpArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_unusedSimpArgs___lam__1___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__0_value)} };
static const lean_object* l_Lean_Linter_unusedSimpArgs___closed__1 = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__1_value;
static const lean_string_object l_Lean_Linter_unusedSimpArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l_Lean_Linter_unusedSimpArgs___closed__2 = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__2_value;
static const lean_string_object l_Lean_Linter_unusedSimpArgs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "unusedSimpArgs"};
static const lean_object* l_Lean_Linter_unusedSimpArgs___closed__3 = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__3_value;
static const lean_ctor_object l_Lean_Linter_unusedSimpArgs___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__8_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Linter_unusedSimpArgs___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__4_value_aux_0),((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__2_value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_Lean_Linter_unusedSimpArgs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__4_value_aux_1),((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__3_value),LEAN_SCALAR_PTR_LITERAL(106, 83, 85, 18, 196, 98, 191, 198)}};
static const lean_object* l_Lean_Linter_unusedSimpArgs___closed__4 = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__4_value;
static const lean_ctor_object l_Lean_Linter_unusedSimpArgs___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__1_value),((lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__4_value)}};
static const lean_object* l_Lean_Linter_unusedSimpArgs___closed__5 = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_unusedSimpArgs = (const lean_object*)&l_Lean_Linter_unusedSimpArgs___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(lean_object* v_upperBound_1_, lean_object* v_i_2_, lean_object* v_simpArgs_3_, lean_object* v_a_4_, lean_object* v_b_5_){
_start:
{
lean_object* v_a_8_; uint8_t v___x_12_; 
v___x_12_ = lean_nat_dec_lt(v_a_4_, v_upperBound_1_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; 
lean_dec(v_a_4_);
v___x_13_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_13_, 0, v_b_5_);
return v___x_13_;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = lean_nat_dec_eq(v_a_4_, v_i_2_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_array_fget_borrowed(v_simpArgs_3_, v_a_4_);
lean_inc(v___x_15_);
v___x_16_ = lean_array_push(v_b_5_, v___x_15_);
v_a_8_ = v___x_16_;
goto v___jp_7_;
}
else
{
v_a_8_ = v_b_5_;
goto v___jp_7_;
}
}
v___jp_7_:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_unsigned_to_nat(1u);
v___x_10_ = lean_nat_add(v_a_4_, v___x_9_);
lean_dec(v_a_4_);
v_a_4_ = v___x_10_;
v_b_5_ = v_a_8_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg___boxed(lean_object* v_upperBound_17_, lean_object* v_i_18_, lean_object* v_simpArgs_19_, lean_object* v_a_20_, lean_object* v_b_21_, lean_object* v___y_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(v_upperBound_17_, v_i_18_, v_simpArgs_19_, v_a_20_, v_b_21_);
lean_dec_ref(v_simpArgs_19_);
lean_dec(v_i_18_);
lean_dec(v_upperBound_17_);
return v_res_23_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_24_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_25_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0);
v___x_26_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
return v___x_26_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1);
v___x_28_ = lean_unsigned_to_nat(0u);
v___x_29_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
lean_ctor_set(v___x_29_, 1, v___x_28_);
lean_ctor_set(v___x_29_, 2, v___x_28_);
lean_ctor_set(v___x_29_, 3, v___x_28_);
lean_ctor_set(v___x_29_, 4, v___x_27_);
lean_ctor_set(v___x_29_, 5, v___x_27_);
lean_ctor_set(v___x_29_, 6, v___x_27_);
lean_ctor_set(v___x_29_, 7, v___x_27_);
lean_ctor_set(v___x_29_, 8, v___x_27_);
lean_ctor_set(v___x_29_, 9, v___x_27_);
lean_ctor_set(v___x_29_, 10, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_30_ = lean_unsigned_to_nat(32u);
v___x_31_ = lean_mk_empty_array_with_capacity(v___x_30_);
v___x_32_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
return v___x_32_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4(void){
_start:
{
size_t v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_33_ = ((size_t)5ULL);
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = lean_unsigned_to_nat(32u);
v___x_36_ = lean_mk_empty_array_with_capacity(v___x_35_);
v___x_37_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3);
v___x_38_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_38_, 0, v___x_37_);
lean_ctor_set(v___x_38_, 1, v___x_36_);
lean_ctor_set(v___x_38_, 2, v___x_34_);
lean_ctor_set(v___x_38_, 3, v___x_34_);
lean_ctor_set_usize(v___x_38_, 4, v___x_33_);
return v___x_38_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_39_ = lean_box(1);
v___x_40_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4);
v___x_41_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1);
v___x_42_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
lean_ctor_set(v___x_42_, 1, v___x_40_);
lean_ctor_set(v___x_42_, 2, v___x_39_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(lean_object* v_msgData_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v___x_47_; lean_object* v_toCold_48_; lean_object* v_env_49_; lean_object* v_options_50_; uint8_t v___x_51_; lean_object* v_env_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_47_ = lean_st_ref_get(v___y_45_);
v_toCold_48_ = lean_ctor_get(v___y_44_, 0);
v_env_49_ = lean_ctor_get(v___x_47_, 0);
lean_inc_ref(v_env_49_);
lean_dec(v___x_47_);
v_options_50_ = lean_ctor_get(v_toCold_48_, 2);
v___x_51_ = 0;
v_env_52_ = l_Lean_Environment_setRecordingDeps(v_env_49_, v___x_51_);
v___x_53_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2);
v___x_54_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5);
lean_inc_ref(v_options_50_);
v___x_55_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_55_, 0, v_env_52_);
lean_ctor_set(v___x_55_, 1, v___x_53_);
lean_ctor_set(v___x_55_, 2, v___x_54_);
lean_ctor_set(v___x_55_, 3, v_options_50_);
v___x_56_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v_msgData_43_);
v___x_57_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_57_, 0, v___x_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___boxed(lean_object* v_msgData_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(v_msgData_58_, v___y_59_, v___y_60_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(lean_object* v_msg_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v_ref_67_; lean_object* v___x_68_; lean_object* v_a_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_77_; 
v_ref_67_ = lean_ctor_get(v___y_64_, 2);
v___x_68_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(v_msg_63_, v___y_64_, v___y_65_);
v_a_69_ = lean_ctor_get(v___x_68_, 0);
v_isSharedCheck_77_ = !lean_is_exclusive(v___x_68_);
if (v_isSharedCheck_77_ == 0)
{
v___x_71_ = v___x_68_;
v_isShared_72_ = v_isSharedCheck_77_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_a_69_);
lean_dec(v___x_68_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_77_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v___x_73_; lean_object* v___x_75_; 
lean_inc(v_ref_67_);
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v_ref_67_);
lean_ctor_set(v___x_73_, 1, v_a_69_);
if (v_isShared_72_ == 0)
{
lean_ctor_set_tag(v___x_71_, 1);
lean_ctor_set(v___x_71_, 0, v___x_73_);
v___x_75_ = v___x_71_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_76_; 
v_reuseFailAlloc_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_76_, 0, v___x_73_);
v___x_75_ = v_reuseFailAlloc_76_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
return v___x_75_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg___boxed(lean_object* v_msg_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(v_msg_78_, v___y_79_, v___y_80_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
return v_res_82_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_91_, lean_object* v_x_92_){
_start:
{
if (lean_obj_tag(v_x_92_) == 1)
{
lean_object* v_pre_93_; 
v_pre_93_ = lean_ctor_get(v_x_92_, 0);
switch(lean_obj_tag(v_pre_93_))
{
case 1:
{
lean_object* v_pre_94_; 
v_pre_94_ = lean_ctor_get(v_pre_93_, 0);
switch(lean_obj_tag(v_pre_94_))
{
case 0:
{
lean_object* v_str_95_; lean_object* v_str_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v_str_95_ = lean_ctor_get(v_x_92_, 1);
v_str_96_ = lean_ctor_get(v_pre_93_, 1);
v___x_97_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_98_ = lean_string_dec_eq(v_str_96_, v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_100_ = lean_string_dec_eq(v_str_96_, v___x_99_);
if (v___x_100_ == 0)
{
return v___x_100_;
}
else
{
lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_101_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_102_ = lean_string_dec_eq(v_str_95_, v___x_101_);
if (v___x_102_ == 0)
{
return v___x_102_;
}
else
{
return v_suppressElabErrors_91_;
}
}
}
else
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_104_ = lean_string_dec_eq(v_str_95_, v___x_103_);
if (v___x_104_ == 0)
{
return v___x_104_;
}
else
{
return v_suppressElabErrors_91_;
}
}
}
case 1:
{
lean_object* v_pre_105_; 
v_pre_105_ = lean_ctor_get(v_pre_94_, 0);
if (lean_obj_tag(v_pre_105_) == 0)
{
lean_object* v_str_106_; lean_object* v_str_107_; lean_object* v_str_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v_str_106_ = lean_ctor_get(v_x_92_, 1);
v_str_107_ = lean_ctor_get(v_pre_93_, 1);
v_str_108_ = lean_ctor_get(v_pre_94_, 1);
v___x_109_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_110_ = lean_string_dec_eq(v_str_108_, v___x_109_);
if (v___x_110_ == 0)
{
return v___x_110_;
}
else
{
lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_112_ = lean_string_dec_eq(v_str_107_, v___x_111_);
if (v___x_112_ == 0)
{
return v___x_112_;
}
else
{
lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_113_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_114_ = lean_string_dec_eq(v_str_106_, v___x_113_);
if (v___x_114_ == 0)
{
return v___x_114_;
}
else
{
return v_suppressElabErrors_91_;
}
}
}
}
else
{
uint8_t v___x_115_; 
v___x_115_ = 0;
return v___x_115_;
}
}
default: 
{
uint8_t v___x_116_; 
v___x_116_ = 0;
return v___x_116_;
}
}
}
case 0:
{
lean_object* v_str_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v_str_117_ = lean_ctor_get(v_x_92_, 1);
v___x_118_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__7));
v___x_119_ = lean_string_dec_eq(v_str_117_, v___x_118_);
if (v___x_119_ == 0)
{
return v___x_119_;
}
else
{
return v_suppressElabErrors_91_;
}
}
default: 
{
uint8_t v___x_120_; 
v___x_120_ = 0;
return v___x_120_;
}
}
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 0;
return v___x_121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_122_, lean_object* v_x_123_){
_start:
{
uint8_t v_suppressElabErrors_boxed_124_; uint8_t v_res_125_; lean_object* v_r_126_; 
v_suppressElabErrors_boxed_124_ = lean_unbox(v_suppressElabErrors_122_);
v_res_125_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_124_, v_x_123_);
lean_dec(v_x_123_);
v_r_126_ = lean_box(v_res_125_);
return v_r_126_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(lean_object* v_opts_127_, lean_object* v_opt_128_){
_start:
{
lean_object* v_name_129_; lean_object* v_defValue_130_; lean_object* v_map_131_; lean_object* v___x_132_; 
v_name_129_ = lean_ctor_get(v_opt_128_, 0);
v_defValue_130_ = lean_ctor_get(v_opt_128_, 1);
v_map_131_ = lean_ctor_get(v_opts_127_, 0);
v___x_132_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_131_, v_name_129_);
if (!lean_is_scalar(v___x_132_))
{
lean_object* v_val_134_; 
v_val_134_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_val_134_);
lean_dec_ref_known(v___x_132_, 1);
if (lean_obj_tag(v_val_134_) == 1)
{
uint8_t v_v_135_; 
v_v_135_ = lean_ctor_get_uint8(v_val_134_, 0);
lean_dec_ref_known(v_val_134_, 0);
return v_v_135_;
}
else
{
uint8_t v___x_136_; 
lean_dec(v_val_134_);
v___x_136_ = lean_unbox(v_defValue_130_);
return v___x_136_;
}
}
else
{
uint8_t v___x_133_; 
v___x_133_ = lean_unbox(v_defValue_130_);
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_opts_137_, lean_object* v_opt_138_){
_start:
{
uint8_t v_res_139_; lean_object* v_r_140_; 
v_res_139_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(v_opts_137_, v_opt_138_);
lean_dec_ref(v_opt_138_);
lean_dec_ref(v_opts_137_);
v_r_140_ = lean_box(v_res_139_);
return v_r_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(lean_object* v_ref_142_, lean_object* v_msgData_143_, uint8_t v_severity_144_, uint8_t v_isSilent_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; uint8_t v___y_153_; lean_object* v___y_154_; lean_object* v___y_155_; uint8_t v___y_156_; lean_object* v_toCold_157_; lean_object* v___y_158_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_190_; uint8_t v___y_191_; uint8_t v___y_192_; uint8_t v___y_193_; lean_object* v___y_194_; lean_object* v___y_214_; lean_object* v___y_215_; uint8_t v___y_216_; lean_object* v___y_217_; uint8_t v___y_218_; uint8_t v___y_219_; lean_object* v___y_220_; uint8_t v___y_224_; uint8_t v___y_225_; uint8_t v___x_235_; uint8_t v___y_237_; uint8_t v___x_243_; 
v___x_235_ = 2;
v___x_243_ = l_Lean_instBEqMessageSeverity_beq(v_severity_144_, v___x_235_);
if (v___x_243_ == 0)
{
v___y_237_ = v___x_243_;
goto v___jp_236_;
}
else
{
uint8_t v___x_244_; 
lean_inc_ref(v_msgData_143_);
v___x_244_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_143_);
if (v___x_244_ == 0)
{
v___y_237_ = v___x_244_;
goto v___jp_236_;
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; 
lean_dec_ref(v_msgData_143_);
v___x_245_ = lean_box(0);
v___x_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
return v___x_246_;
}
}
v___jp_149_:
{
lean_object* v_currNamespace_159_; lean_object* v_openDecls_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v_env_165_; lean_object* v_nextMacroScope_166_; lean_object* v_ngen_167_; lean_object* v_auxDeclNGen_168_; lean_object* v_traceState_169_; lean_object* v_cache_170_; lean_object* v_recordedDeps_171_; lean_object* v_messages_172_; lean_object* v_infoState_173_; lean_object* v_snapshotTasks_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_185_; 
v_currNamespace_159_ = lean_ctor_get(v_toCold_157_, 4);
v_openDecls_160_ = lean_ctor_get(v_toCold_157_, 5);
lean_inc(v_openDecls_160_);
lean_inc(v_currNamespace_159_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_currNamespace_159_);
lean_ctor_set(v___x_161_, 1, v_openDecls_160_);
v___x_162_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_161_);
lean_ctor_set(v___x_162_, 1, v___y_155_);
lean_inc_ref(v___y_150_);
lean_inc_ref(v___y_154_);
v___x_163_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_163_, 0, v___y_154_);
lean_ctor_set(v___x_163_, 1, v___y_151_);
lean_ctor_set(v___x_163_, 2, v___y_152_);
lean_ctor_set(v___x_163_, 3, v___y_150_);
lean_ctor_set(v___x_163_, 4, v___x_162_);
lean_ctor_set_uint8(v___x_163_, sizeof(void*)*5, v___y_153_);
lean_ctor_set_uint8(v___x_163_, sizeof(void*)*5 + 1, v___y_156_);
lean_ctor_set_uint8(v___x_163_, sizeof(void*)*5 + 2, v_isSilent_145_);
v___x_164_ = lean_st_ref_take(v___y_158_);
v_env_165_ = lean_ctor_get(v___x_164_, 0);
v_nextMacroScope_166_ = lean_ctor_get(v___x_164_, 1);
v_ngen_167_ = lean_ctor_get(v___x_164_, 2);
v_auxDeclNGen_168_ = lean_ctor_get(v___x_164_, 3);
v_traceState_169_ = lean_ctor_get(v___x_164_, 4);
v_cache_170_ = lean_ctor_get(v___x_164_, 5);
v_recordedDeps_171_ = lean_ctor_get(v___x_164_, 6);
v_messages_172_ = lean_ctor_get(v___x_164_, 7);
v_infoState_173_ = lean_ctor_get(v___x_164_, 8);
v_snapshotTasks_174_ = lean_ctor_get(v___x_164_, 9);
v_isSharedCheck_185_ = !lean_is_exclusive(v___x_164_);
if (v_isSharedCheck_185_ == 0)
{
v___x_176_ = v___x_164_;
v_isShared_177_ = v_isSharedCheck_185_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_snapshotTasks_174_);
lean_inc(v_infoState_173_);
lean_inc(v_messages_172_);
lean_inc(v_recordedDeps_171_);
lean_inc(v_cache_170_);
lean_inc(v_traceState_169_);
lean_inc(v_auxDeclNGen_168_);
lean_inc(v_ngen_167_);
lean_inc(v_nextMacroScope_166_);
lean_inc(v_env_165_);
lean_dec(v___x_164_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_185_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_178_ = lean_box(0);
v___x_179_ = l_Lean_MessageLog_add(v___x_163_, v_messages_172_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 7, v___x_179_);
v___x_181_ = v___x_176_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v_env_165_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v_nextMacroScope_166_);
lean_ctor_set(v_reuseFailAlloc_184_, 2, v_ngen_167_);
lean_ctor_set(v_reuseFailAlloc_184_, 3, v_auxDeclNGen_168_);
lean_ctor_set(v_reuseFailAlloc_184_, 4, v_traceState_169_);
lean_ctor_set(v_reuseFailAlloc_184_, 5, v_cache_170_);
lean_ctor_set(v_reuseFailAlloc_184_, 6, v_recordedDeps_171_);
lean_ctor_set(v_reuseFailAlloc_184_, 7, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_184_, 8, v_infoState_173_);
lean_ctor_set(v_reuseFailAlloc_184_, 9, v_snapshotTasks_174_);
v___x_181_ = v_reuseFailAlloc_184_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_st_ref_put(v___y_158_, v___x_181_);
v___x_183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_183_, 0, v___x_178_);
return v___x_183_;
}
}
}
v___jp_186_:
{
lean_object* v_fileName_195_; lean_object* v_fileMap_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_212_; 
v_fileName_195_ = lean_ctor_get(v___y_189_, 0);
v_fileMap_196_ = lean_ctor_get(v___y_189_, 1);
v___x_197_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_143_);
v___x_198_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(v___x_197_, v___y_146_, v___y_147_);
v_a_199_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_212_ == 0)
{
v___x_201_ = v___x_198_;
v_isShared_202_ = v_isSharedCheck_212_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_212_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
lean_inc_ref_n(v_fileMap_196_, 2);
v___x_203_ = l_Lean_FileMap_toPosition(v_fileMap_196_, v___y_190_);
lean_dec(v___y_190_);
v___x_204_ = l_Lean_FileMap_toPosition(v_fileMap_196_, v___y_194_);
lean_dec(v___y_194_);
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
v___x_206_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___closed__0));
if (v___y_191_ == 0)
{
lean_del_object(v___x_201_);
lean_dec_ref(v___y_187_);
v___y_150_ = v___x_206_;
v___y_151_ = v___x_203_;
v___y_152_ = v___x_205_;
v___y_153_ = v___y_192_;
v___y_154_ = v_fileName_195_;
v___y_155_ = v_a_199_;
v___y_156_ = v___y_193_;
v_toCold_157_ = v___y_188_;
v___y_158_ = v___y_147_;
goto v___jp_149_;
}
else
{
uint8_t v___x_207_; 
lean_inc(v_a_199_);
v___x_207_ = l_Lean_MessageData_hasTag(v___y_187_, v_a_199_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; lean_object* v___x_210_; 
lean_dec_ref_known(v___x_205_, 1);
lean_dec_ref(v___x_203_);
lean_dec(v_a_199_);
v___x_208_ = lean_box(0);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 0, v___x_208_);
v___x_210_ = v___x_201_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_208_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
else
{
lean_del_object(v___x_201_);
v___y_150_ = v___x_206_;
v___y_151_ = v___x_203_;
v___y_152_ = v___x_205_;
v___y_153_ = v___y_192_;
v___y_154_ = v_fileName_195_;
v___y_155_ = v_a_199_;
v___y_156_ = v___y_193_;
v_toCold_157_ = v___y_188_;
v___y_158_ = v___y_147_;
goto v___jp_149_;
}
}
}
}
v___jp_213_:
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_Syntax_getTailPos_x3f(v___y_217_, v___y_218_);
lean_dec(v___y_217_);
if (!lean_is_scalar(v___x_221_))
{
lean_object* v_val_222_; 
v_val_222_ = lean_ctor_get(v___x_221_, 0);
lean_inc(v_val_222_);
lean_dec_ref_known(v___x_221_, 1);
v___y_187_ = v___y_214_;
v___y_188_ = v___y_215_;
v___y_189_ = v___y_215_;
v___y_190_ = v___y_220_;
v___y_191_ = v___y_216_;
v___y_192_ = v___y_218_;
v___y_193_ = v___y_219_;
v___y_194_ = v_val_222_;
goto v___jp_186_;
}
else
{
lean_inc(v___y_220_);
v___y_187_ = v___y_214_;
v___y_188_ = v___y_215_;
v___y_189_ = v___y_215_;
v___y_190_ = v___y_220_;
v___y_191_ = v___y_216_;
v___y_192_ = v___y_218_;
v___y_193_ = v___y_219_;
v___y_194_ = v___y_220_;
goto v___jp_186_;
}
}
v___jp_223_:
{
lean_object* v_toCold_226_; lean_object* v_ref_227_; uint8_t v_suppressElabErrors_228_; lean_object* v___x_229_; lean_object* v___f_230_; lean_object* v_ref_231_; lean_object* v___x_232_; 
v_toCold_226_ = lean_ctor_get(v___y_146_, 0);
v_ref_227_ = lean_ctor_get(v___y_146_, 2);
v_suppressElabErrors_228_ = lean_ctor_get_uint8(v___y_146_, sizeof(void*)*3 + 2);
v___x_229_ = lean_box(v_suppressElabErrors_228_);
v___f_230_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_230_, 0, v___x_229_);
v_ref_231_ = l_Lean_replaceRef(v_ref_142_, v_ref_227_);
v___x_232_ = l_Lean_Syntax_getPos_x3f(v_ref_231_, v___y_224_);
if (!lean_is_scalar(v___x_232_))
{
lean_object* v_val_234_; 
v_val_234_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_val_234_);
lean_dec_ref_known(v___x_232_, 1);
v___y_214_ = v___f_230_;
v___y_215_ = v_toCold_226_;
v___y_216_ = v_suppressElabErrors_228_;
v___y_217_ = v_ref_231_;
v___y_218_ = v___y_224_;
v___y_219_ = v___y_225_;
v___y_220_ = v_val_234_;
goto v___jp_213_;
}
else
{
lean_object* v___x_233_; 
v___x_233_ = lean_unsigned_to_nat(0u);
v___y_214_ = v___f_230_;
v___y_215_ = v_toCold_226_;
v___y_216_ = v_suppressElabErrors_228_;
v___y_217_ = v_ref_231_;
v___y_218_ = v___y_224_;
v___y_219_ = v___y_225_;
v___y_220_ = v___x_233_;
goto v___jp_213_;
}
}
v___jp_236_:
{
uint8_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = 1;
v___x_239_ = l_Lean_instBEqMessageSeverity_beq(v_severity_144_, v___x_238_);
if (v___x_239_ == 0)
{
v___y_224_ = v___y_237_;
v___y_225_ = v_severity_144_;
goto v___jp_223_;
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_240_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_146_);
v___x_241_ = l_Lean_warningAsError;
v___x_242_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(v___x_240_, v___x_241_);
lean_dec_ref(v___x_240_);
if (v___x_242_ == 0)
{
v___y_224_ = v___y_237_;
v___y_225_ = v_severity_144_;
goto v___jp_223_;
}
else
{
v___y_224_ = v___y_237_;
v___y_225_ = v___x_235_;
goto v___jp_223_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_247_, lean_object* v_msgData_248_, lean_object* v_severity_249_, lean_object* v_isSilent_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_){
_start:
{
uint8_t v_severity_boxed_254_; uint8_t v_isSilent_boxed_255_; lean_object* v_res_256_; 
v_severity_boxed_254_ = lean_unbox(v_severity_249_);
v_isSilent_boxed_255_ = lean_unbox(v_isSilent_250_);
v_res_256_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(v_ref_247_, v_msgData_248_, v_severity_boxed_254_, v_isSilent_boxed_255_, v___y_251_, v___y_252_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
lean_dec(v_ref_247_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(lean_object* v_ref_257_, lean_object* v_msgData_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
uint8_t v___x_262_; uint8_t v___x_263_; lean_object* v___x_264_; 
v___x_262_ = 1;
v___x_263_ = 0;
v___x_264_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(v_ref_257_, v_msgData_258_, v___x_262_, v___x_263_, v___y_259_, v___y_260_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0___boxed(lean_object* v_ref_265_, lean_object* v_msgData_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(v_ref_265_, v_msgData_266_, v___y_267_, v___y_268_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v_ref_265_);
return v_res_270_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0));
v___x_273_ = l_Lean_stringToMessageData(v___x_272_);
return v___x_273_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2));
v___x_276_ = l_Lean_stringToMessageData(v___x_275_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(lean_object* v_linterOption_277_, lean_object* v_stx_278_, lean_object* v_msg_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_name_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_301_; 
v_name_283_ = lean_ctor_get(v_linterOption_277_, 0);
v_isSharedCheck_301_ = !lean_is_exclusive(v_linterOption_277_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; 
v_unused_302_ = lean_ctor_get(v_linterOption_277_, 1);
lean_dec(v_unused_302_);
v___x_285_ = v_linterOption_277_;
v_isShared_286_ = v_isSharedCheck_301_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_name_283_);
lean_dec(v_linterOption_277_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_301_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_290_; 
v___x_287_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1, &l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1);
lean_inc(v_name_283_);
v___x_288_ = l_Lean_MessageData_ofName(v_name_283_);
if (v_isShared_286_ == 0)
{
lean_ctor_set_tag(v___x_285_, 8);
lean_ctor_set(v___x_285_, 1, v___x_288_);
lean_ctor_set(v___x_285_, 0, v___x_287_);
v___x_290_ = v___x_285_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v___x_288_);
v___x_290_ = v_reuseFailAlloc_300_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v_disable_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_291_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3, &l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3);
v___x_292_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_290_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
v_disable_293_ = l_Lean_MessageData_note(v___x_292_);
v___x_294_ = l_Lean_Linter_linterMessageTag;
v___x_295_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_295_, 0, v_msg_279_);
lean_ctor_set(v___x_295_, 1, v_disable_293_);
v___x_296_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_296_, 0, v___x_294_);
lean_ctor_set(v___x_296_, 1, v___x_295_);
v___x_297_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_297_, 0, v_name_283_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
lean_inc(v_stx_278_);
v___x_298_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_298_, 0, v_stx_278_);
lean_ctor_set(v___x_298_, 1, v___x_297_);
v___x_299_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(v_stx_278_, v___x_298_, v___y_280_, v___y_281_);
lean_dec(v_stx_278_);
return v___x_299_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___boxed(lean_object* v_linterOption_303_, lean_object* v_stx_304_, lean_object* v_msg_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(v_linterOption_303_, v_stx_304_, v_msg_305_, v___y_306_, v___y_307_);
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
return v_res_309_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__2));
v___x_315_ = l_Lean_stringToMessageData(v___x_314_);
return v___x_315_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__12));
v___x_333_ = l_Lean_stringToMessageData(v___x_332_);
return v___x_333_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13);
v___x_335_ = l_Lean_MessageData_note(v___x_334_);
return v___x_335_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__15));
v___x_338_ = l_Lean_stringToMessageData(v___x_337_);
return v___x_338_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__17));
v___x_341_ = l_Lean_stringToMessageData(v___x_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused(lean_object* v_stx_342_, lean_object* v_i_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v_hint_350_; lean_object* v___y_351_; lean_object* v___y_352_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v_simpArgs_358_; lean_object* v___y_360_; lean_object* v___y_361_; lean_object* v___x_409_; uint8_t v___x_410_; 
v___x_356_ = lean_box(0);
v___x_357_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__1));
v_simpArgs_358_ = l_Lean_Elab_Tactic_getSimpParams(v_stx_342_);
v___x_409_ = lean_array_get_size(v_simpArgs_358_);
v___x_410_ = lean_nat_dec_lt(v_i_343_, v___x_409_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
lean_dec_ref(v_simpArgs_358_);
v___x_411_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16);
v___x_412_ = l_Nat_reprFast(v_i_343_);
v___x_413_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_413_, 0, v___x_412_);
v___x_414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
v___x_415_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_411_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
v___x_416_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18);
v___x_417_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_417_, 0, v___x_415_);
lean_ctor_set(v___x_417_, 1, v___x_416_);
v___x_418_ = l_Lean_MessageData_ofSyntax(v_stx_342_);
v___x_419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_417_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
v___x_420_ = l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(v___x_419_, v_a_344_, v_a_345_);
return v___x_420_;
}
else
{
v___y_360_ = v_a_344_;
v___y_361_ = v_a_345_;
goto v___jp_359_;
}
v___jp_347_:
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_353_ = l_Lean_Elab_Tactic_linter_unusedSimpArgs;
v___x_354_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_354_, 0, v___y_349_);
lean_ctor_set(v___x_354_, 1, v_hint_350_);
v___x_355_ = l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(v___x_353_, v___y_348_, v___x_354_, v___y_351_, v___y_352_);
return v___x_355_;
}
v___jp_359_:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v_argStx_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v_msg_368_; lean_object* v_otherArgs_369_; lean_object* v___x_370_; 
v___x_362_ = lean_array_get_size(v_simpArgs_358_);
v___x_363_ = lean_unsigned_to_nat(0u);
v_argStx_364_ = lean_array_get(v___x_356_, v_simpArgs_358_, v_i_343_);
v___x_365_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3);
lean_inc(v_argStx_364_);
v___x_366_ = l_Lean_MessageData_ofSyntax(v_argStx_364_);
v___x_367_ = l_Lean_indentD(v___x_366_);
v_msg_368_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msg_368_, 0, v___x_365_);
lean_ctor_set(v_msg_368_, 1, v___x_367_);
v_otherArgs_369_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__4));
v___x_370_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(v___x_362_, v_i_343_, v_simpArgs_358_, v___x_363_, v_otherArgs_369_);
lean_dec_ref(v_simpArgs_358_);
if (lean_ptr_tag(v___x_370_) == 0)
{
lean_object* v_a_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; uint8_t v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; lean_object* v___x_384_; 
v_a_371_ = lean_ctor_get(v___x_370_, 0);
lean_inc(v_a_371_);
lean_dec_ref_known(v___x_370_, 1);
lean_inc(v_stx_342_);
v___x_372_ = l_Lean_Elab_Tactic_setSimpParams(v_stx_342_, v_a_371_);
lean_dec(v_a_371_);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_357_);
lean_ctor_set(v___x_373_, 1, v___x_372_);
v___x_374_ = lean_box(0);
v___x_375_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_375_, 0, v___x_373_);
lean_ctor_set(v___x_375_, 1, v___x_374_);
lean_ctor_set(v___x_375_, 2, v___x_374_);
lean_ctor_set(v___x_375_, 3, v___x_374_);
lean_ctor_set(v___x_375_, 4, v___x_374_);
lean_ctor_set(v___x_375_, 5, v___x_374_);
v___x_376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_376_, 0, v_stx_342_);
v___x_377_ = 4;
v___x_378_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_378_, 0, v___x_375_);
lean_ctor_set(v___x_378_, 1, v___x_376_);
lean_ctor_set(v___x_378_, 2, v___x_374_);
lean_ctor_set_uint8(v___x_378_, sizeof(void*)*3, v___x_377_);
v___x_379_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__7));
v___x_380_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_mk_empty_array_with_capacity(v___x_380_);
v___x_382_ = lean_array_push(v___x_381_, v___x_378_);
v___x_383_ = 0;
v___x_384_ = l_Lean_MessageData_hint(v___x_379_, v___x_382_, v___x_374_, v___x_374_, v___x_383_, v___y_360_, v___y_361_);
lean_dec_ref(v___x_382_);
if (lean_ptr_tag(v___x_384_) == 0)
{
lean_object* v_a_385_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_a_385_ = lean_ctor_get(v___x_384_, 0);
lean_inc(v_a_385_);
lean_dec_ref_known(v___x_384_, 1);
lean_inc(v_argStx_364_);
v___x_386_ = l_Lean_Syntax_getKind(v_argStx_364_);
v___x_387_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11));
v___x_388_ = lean_name_eq(v___x_386_, v___x_387_);
lean_dec(v___x_386_);
if (v___x_388_ == 0)
{
v___y_348_ = v_argStx_364_;
v___y_349_ = v_msg_368_;
v_hint_350_ = v_a_385_;
v___y_351_ = v___y_360_;
v___y_352_ = v___y_361_;
goto v___jp_347_;
}
else
{
lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_389_ = l_Lean_Syntax_getArg(v_argStx_364_, v___x_380_);
v___x_390_ = l_Lean_Syntax_isNone(v___x_389_);
lean_dec(v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14);
v___x_392_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_392_, 0, v_a_385_);
lean_ctor_set(v___x_392_, 1, v___x_391_);
v___y_348_ = v_argStx_364_;
v___y_349_ = v_msg_368_;
v_hint_350_ = v___x_392_;
v___y_351_ = v___y_360_;
v___y_352_ = v___y_361_;
goto v___jp_347_;
}
else
{
v___y_348_ = v_argStx_364_;
v___y_349_ = v_msg_368_;
v_hint_350_ = v_a_385_;
v___y_351_ = v___y_360_;
v___y_352_ = v___y_361_;
goto v___jp_347_;
}
}
}
else
{
lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_400_; 
lean_dec_ref_known(v_msg_368_, 2);
lean_dec(v_argStx_364_);
v_a_393_ = lean_ctor_get(v___x_384_, 0);
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_384_);
if (v_isSharedCheck_400_ == 0)
{
v___x_395_ = v___x_384_;
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_dec(v___x_384_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_400_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_398_; 
if (v_isShared_396_ == 0)
{
v___x_398_ = v___x_395_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_a_393_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
else
{
lean_object* v_a_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_408_; 
lean_dec_ref_known(v_msg_368_, 2);
lean_dec(v_argStx_364_);
lean_dec(v_stx_342_);
v_a_401_ = lean_ctor_get(v___x_370_, 0);
v_isSharedCheck_408_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_408_ == 0)
{
v___x_403_ = v___x_370_;
v_isShared_404_ = v_isSharedCheck_408_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_a_401_);
lean_dec(v___x_370_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_408_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_406_; 
if (v_isShared_404_ == 0)
{
v___x_406_ = v___x_403_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_a_401_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed(lean_object* v_stx_421_, lean_object* v_i_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused(v_stx_421_, v_i_422_, v_a_423_, v_a_424_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_i_422_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1(lean_object* v_upperBound_427_, lean_object* v_i_428_, lean_object* v_simpArgs_429_, lean_object* v_inst_430_, lean_object* v_R_431_, lean_object* v_a_432_, lean_object* v_b_433_, lean_object* v_c_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(v_upperBound_427_, v_i_428_, v_simpArgs_429_, v_a_432_, v_b_433_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___boxed(lean_object* v_upperBound_439_, lean_object* v_i_440_, lean_object* v_simpArgs_441_, lean_object* v_inst_442_, lean_object* v_R_443_, lean_object* v_a_444_, lean_object* v_b_445_, lean_object* v_c_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1(v_upperBound_439_, v_i_440_, v_simpArgs_441_, v_inst_442_, v_R_443_, v_a_444_, v_b_445_, v_c_446_, v___y_447_, v___y_448_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
lean_dec_ref(v_simpArgs_441_);
lean_dec(v_i_440_);
lean_dec(v_upperBound_439_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2(lean_object* v_00_u03b1_451_, lean_object* v_msg_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(v_msg_452_, v___y_453_, v___y_454_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___boxed(lean_object* v_00_u03b1_457_, lean_object* v_msg_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2(v_00_u03b1_457_, v_msg_458_, v___y_459_, v___y_460_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
return v_res_462_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_unusedSimpArgs___lam__0(lean_object* v_x1_463_, lean_object* v_x2_464_){
_start:
{
lean_object* v_fst_465_; lean_object* v_fst_466_; lean_object* v_start_467_; lean_object* v_start_468_; uint8_t v___x_469_; 
v_fst_465_ = lean_ctor_get(v_x1_463_, 0);
v_fst_466_ = lean_ctor_get(v_x2_464_, 0);
v_start_467_ = lean_ctor_get(v_fst_465_, 0);
v_start_468_ = lean_ctor_get(v_fst_466_, 0);
v___x_469_ = lean_nat_dec_lt(v_start_467_, v_start_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__0___boxed(lean_object* v_x1_470_, lean_object* v_x2_471_){
_start:
{
uint8_t v_res_472_; lean_object* v_r_473_; 
v_res_472_ = l_Lean_Linter_unusedSimpArgs___lam__0(v_x1_470_, v_x2_471_);
lean_dec_ref(v_x2_471_);
lean_dec_ref(v_x1_470_);
v_r_473_ = lean_box(v_res_472_);
return v_r_473_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(lean_object* v_upperBound_474_, lean_object* v_snd_475_, lean_object* v_fst_476_, lean_object* v_a_477_, lean_object* v_b_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v_a_483_; uint8_t v___x_487_; 
v___x_487_ = lean_nat_dec_lt(v_a_477_, v_upperBound_474_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; 
lean_dec(v_a_477_);
lean_dec(v_fst_476_);
v___x_488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_488_, 0, v_b_478_);
return v___x_488_;
}
else
{
uint8_t v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_489_ = 0;
v___x_490_ = lean_box(0);
v___x_491_ = lean_box(v___x_489_);
v___x_492_ = lean_array_get(v___x_491_, v_snd_475_, v_a_477_);
lean_dec(v___x_491_);
v___x_493_ = lean_unbox(v___x_492_);
lean_dec(v___x_492_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; lean_object* v___x_495_; 
lean_inc(v_a_477_);
lean_inc(v_fst_476_);
v___x_494_ = lean_alloc_closure((void*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed), 5, 2);
lean_closure_set(v___x_494_, 0, v_fst_476_);
lean_closure_set(v___x_494_, 1, v_a_477_);
v___x_495_ = l_Lean_Elab_Command_liftCoreM___redArg(v___x_494_, v___y_479_, v___y_480_);
if (lean_ptr_tag(v___x_495_) == 0)
{
lean_dec_ref_known(v___x_495_, 1);
v_a_483_ = v___x_490_;
goto v___jp_482_;
}
else
{
lean_dec(v_a_477_);
lean_dec(v_fst_476_);
return v___x_495_;
}
}
else
{
v_a_483_ = v___x_490_;
goto v___jp_482_;
}
}
v___jp_482_:
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = lean_unsigned_to_nat(1u);
v___x_485_ = lean_nat_add(v_a_477_, v___x_484_);
lean_dec(v_a_477_);
v_a_477_ = v___x_485_;
v_b_478_ = v_a_483_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg___boxed(lean_object* v_upperBound_496_, lean_object* v_snd_497_, lean_object* v_fst_498_, lean_object* v_a_499_, lean_object* v_b_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(v_upperBound_496_, v_snd_497_, v_fst_498_, v_a_499_, v_b_500_, v___y_501_, v___y_502_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec_ref(v_snd_497_);
lean_dec(v_upperBound_496_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(lean_object* v_as_505_, size_t v_sz_506_, size_t v_i_507_, lean_object* v_b_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
uint8_t v___x_512_; 
v___x_512_ = lean_usize_dec_lt(v_i_507_, v_sz_506_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; 
v___x_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_513_, 0, v_b_508_);
return v___x_513_;
}
else
{
lean_object* v_a_514_; lean_object* v_snd_515_; lean_object* v_fst_516_; lean_object* v_snd_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v_a_514_ = lean_array_uget_borrowed(v_as_505_, v_i_507_);
v_snd_515_ = lean_ctor_get(v_a_514_, 1);
v_fst_516_ = lean_ctor_get(v_snd_515_, 0);
v_snd_517_ = lean_ctor_get(v_snd_515_, 1);
v___x_518_ = lean_box(0);
v___x_519_ = lean_array_get_size(v_snd_517_);
v___x_520_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_516_);
v___x_521_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(v___x_519_, v_snd_517_, v_fst_516_, v___x_520_, v___x_518_, v___y_509_, v___y_510_);
if (lean_ptr_tag(v___x_521_) == 0)
{
size_t v___x_522_; size_t v___x_523_; 
lean_dec_ref_known(v___x_521_, 1);
v___x_522_ = ((size_t)1ULL);
v___x_523_ = lean_usize_add(v_i_507_, v___x_522_);
v_i_507_ = v___x_523_;
v_b_508_ = v___x_518_;
goto _start;
}
else
{
return v___x_521_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8___boxed(lean_object* v_as_525_, lean_object* v_sz_526_, lean_object* v_i_527_, lean_object* v_b_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
size_t v_sz_boxed_532_; size_t v_i_boxed_533_; lean_object* v_res_534_; 
v_sz_boxed_532_ = lean_unbox_usize(v_sz_526_);
lean_dec(v_sz_526_);
v_i_boxed_533_ = lean_unbox_usize(v_i_527_);
lean_dec(v_i_527_);
v_res_534_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(v_as_525_, v_sz_boxed_532_, v_i_boxed_533_, v_b_528_, v___y_529_, v___y_530_);
lean_dec(v___y_530_);
lean_dec_ref(v___y_529_);
lean_dec_ref(v_as_525_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(lean_object* v_x_535_, lean_object* v_x_536_){
_start:
{
if (!lean_is_scalar(v_x_536_))
{
lean_object* v_key_537_; lean_object* v_value_538_; lean_object* v_tail_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
v_key_537_ = lean_ctor_get(v_x_536_, 0);
v_value_538_ = lean_ctor_get(v_x_536_, 1);
v_tail_539_ = lean_ctor_get(v_x_536_, 2);
lean_inc(v_value_538_);
lean_inc(v_key_537_);
v___x_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_540_, 0, v_key_537_);
lean_ctor_set(v___x_540_, 1, v_value_538_);
v___x_541_ = lean_array_push(v_x_535_, v___x_540_);
v_x_535_ = v___x_541_;
v_x_536_ = v_tail_539_;
goto _start;
}
else
{
return v_x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10___boxed(lean_object* v_x_543_, lean_object* v_x_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(v_x_543_, v_x_544_);
lean_dec(v_x_544_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(lean_object* v_as_546_, size_t v_i_547_, size_t v_stop_548_, lean_object* v_b_549_){
_start:
{
uint8_t v___x_550_; 
v___x_550_ = lean_usize_dec_eq(v_i_547_, v_stop_548_);
if (v___x_550_ == 0)
{
lean_object* v___x_551_; lean_object* v___x_552_; size_t v___x_553_; size_t v___x_554_; 
v___x_551_ = lean_array_uget_borrowed(v_as_546_, v_i_547_);
v___x_552_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(v_b_549_, v___x_551_);
v___x_553_ = ((size_t)1ULL);
v___x_554_ = lean_usize_add(v_i_547_, v___x_553_);
v_i_547_ = v___x_554_;
v_b_549_ = v___x_552_;
goto _start;
}
else
{
return v_b_549_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11___boxed(lean_object* v_as_556_, lean_object* v_i_557_, lean_object* v_stop_558_, lean_object* v_b_559_){
_start:
{
size_t v_i_boxed_560_; size_t v_stop_boxed_561_; lean_object* v_res_562_; 
v_i_boxed_560_ = lean_unbox_usize(v_i_557_);
lean_dec(v_i_557_);
v_stop_boxed_561_ = lean_unbox_usize(v_stop_558_);
lean_dec(v_stop_558_);
v_res_562_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(v_as_556_, v_i_boxed_560_, v_stop_boxed_561_, v_b_559_);
lean_dec_ref(v_as_556_);
return v_res_562_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_564_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(lean_object* v_o_565_, lean_object* v___y_566_){
_start:
{
lean_object* v___x_568_; lean_object* v_env_569_; lean_object* v___x_570_; lean_object* v_toEnvExtension_571_; lean_object* v_asyncMode_572_; lean_object* v___x_573_; uint8_t v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v_state_577_; lean_object* v_merged_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_586_; 
v___x_568_ = lean_st_ref_get(v___y_566_);
v_env_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc_ref(v_env_569_);
lean_dec(v___x_568_);
v___x_570_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_571_ = lean_ctor_get(v___x_570_, 0);
v_asyncMode_572_ = lean_ctor_get(v_toEnvExtension_571_, 2);
v___x_573_ = lean_box(0);
v___x_574_ = 0;
v___x_575_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0);
v___x_576_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_575_, v_toEnvExtension_571_, v_env_569_, v_asyncMode_572_, v___x_573_, v___x_574_);
lean_dec_ref(v_env_569_);
v_state_577_ = lean_ctor_get(v___x_576_, 1);
lean_inc(v_state_577_);
lean_dec(v___x_576_);
v_merged_578_ = lean_ctor_get(v_state_577_, 0);
v_isSharedCheck_586_ = !lean_is_exclusive(v_state_577_);
if (v_isSharedCheck_586_ == 0)
{
lean_object* v_unused_587_; 
v_unused_587_ = lean_ctor_get(v_state_577_, 1);
lean_dec(v_unused_587_);
v___x_580_ = v_state_577_;
v_isShared_581_ = v_isSharedCheck_586_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_merged_578_);
lean_dec(v_state_577_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_586_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 1, v_merged_578_);
lean_ctor_set(v___x_580_, 0, v_o_565_);
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_o_565_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_merged_578_);
v___x_583_ = v_reuseFailAlloc_585_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_584_; 
v___x_584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
return v___x_584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___boxed(lean_object* v_o_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(v_o_588_, v___y_589_);
lean_dec(v___y_589_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v_scopes_597_; lean_object* v___x_598_; lean_object* v_opts_599_; lean_object* v___x_600_; 
v___x_595_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_596_ = lean_st_ref_get(v___y_593_);
v_scopes_597_ = lean_ctor_get(v___x_596_, 2);
lean_inc(v_scopes_597_);
lean_dec(v___x_596_);
v___x_598_ = l_List_head_x21___redArg(v___x_595_, v_scopes_597_);
lean_dec(v_scopes_597_);
v_opts_599_ = lean_ctor_get(v___x_598_, 1);
lean_inc_ref(v_opts_599_);
lean_dec(v___x_598_);
v___x_600_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(v_opts_599_, v___y_593_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0___boxed(lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(v___y_601_, v___y_602_);
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(lean_object* v_a_605_, lean_object* v_x_606_){
_start:
{
if (!lean_is_scalar(v_x_606_))
{
lean_object* v_key_608_; lean_object* v_value_609_; lean_object* v_tail_610_; uint8_t v___x_611_; 
v_key_608_ = lean_ctor_get(v_x_606_, 0);
v_value_609_ = lean_ctor_get(v_x_606_, 1);
v_tail_610_ = lean_ctor_get(v_x_606_, 2);
v___x_611_ = l_Lean_Syntax_instBEqRange_beq(v_key_608_, v_a_605_);
if (v___x_611_ == 0)
{
v_x_606_ = v_tail_610_;
goto _start;
}
else
{
lean_object* v___x_613_; 
lean_inc(v_value_609_);
v___x_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_613_, 0, v_value_609_);
return v___x_613_;
}
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_box(0);
return v___x_607_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg___boxed(lean_object* v_a_614_, lean_object* v_x_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(v_a_614_, v_x_615_);
lean_dec(v_x_615_);
lean_dec_ref(v_a_614_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(lean_object* v_m_617_, lean_object* v_a_618_){
_start:
{
lean_object* v_buckets_619_; lean_object* v___x_620_; uint64_t v___x_621_; uint64_t v___x_622_; uint64_t v___x_623_; uint64_t v_fold_624_; uint64_t v___x_625_; uint64_t v___x_626_; uint64_t v___x_627_; size_t v___x_628_; size_t v___x_629_; size_t v___x_630_; size_t v___x_631_; size_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v_buckets_619_ = lean_ctor_get(v_m_617_, 1);
v___x_620_ = lean_array_get_size(v_buckets_619_);
v___x_621_ = l_Lean_Syntax_instHashableRange_hash(v_a_618_);
v___x_622_ = 32ULL;
v___x_623_ = lean_uint64_shift_right(v___x_621_, v___x_622_);
v_fold_624_ = lean_uint64_xor(v___x_621_, v___x_623_);
v___x_625_ = 16ULL;
v___x_626_ = lean_uint64_shift_right(v_fold_624_, v___x_625_);
v___x_627_ = lean_uint64_xor(v_fold_624_, v___x_626_);
v___x_628_ = lean_uint64_to_usize(v___x_627_);
v___x_629_ = lean_usize_of_nat(v___x_620_);
v___x_630_ = ((size_t)1ULL);
v___x_631_ = lean_usize_sub(v___x_629_, v___x_630_);
v___x_632_ = lean_usize_land(v___x_628_, v___x_631_);
v___x_633_ = lean_array_uget_borrowed(v_buckets_619_, v___x_632_);
v___x_634_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(v_a_618_, v___x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg___boxed(lean_object* v_m_635_, lean_object* v_a_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(v_m_635_, v_a_636_);
lean_dec_ref(v_a_636_);
lean_dec_ref(v_m_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(uint8_t v___x_638_, lean_object* v_as_639_, lean_object* v_bs_640_, lean_object* v_i_641_, lean_object* v_cs_642_){
_start:
{
uint8_t v___y_644_; lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_650_ = lean_array_get_size(v_as_639_);
v___x_651_ = lean_nat_dec_lt(v_i_641_, v___x_650_);
if (v___x_651_ == 0)
{
lean_dec(v_i_641_);
return v_cs_642_;
}
else
{
lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_652_ = lean_array_get_size(v_bs_640_);
v___x_653_ = lean_nat_dec_lt(v_i_641_, v___x_652_);
if (v___x_653_ == 0)
{
lean_dec(v_i_641_);
return v_cs_642_;
}
else
{
lean_object* v_a_654_; uint8_t v___x_655_; 
v_a_654_ = lean_array_fget_borrowed(v_as_639_, v_i_641_);
v___x_655_ = lean_unbox(v_a_654_);
if (v___x_655_ == 0)
{
lean_object* v_b_656_; uint8_t v___x_657_; 
v_b_656_ = lean_array_fget_borrowed(v_bs_640_, v_i_641_);
v___x_657_ = lean_unbox(v_b_656_);
v___y_644_ = v___x_657_;
goto v___jp_643_;
}
else
{
v___y_644_ = v___x_638_;
goto v___jp_643_;
}
}
}
v___jp_643_:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_645_ = lean_unsigned_to_nat(1u);
v___x_646_ = lean_nat_add(v_i_641_, v___x_645_);
lean_dec(v_i_641_);
v___x_647_ = lean_box(v___y_644_);
v___x_648_ = lean_array_push(v_cs_642_, v___x_647_);
v_i_641_ = v___x_646_;
v_cs_642_ = v___x_648_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3___boxed(lean_object* v___x_658_, lean_object* v_as_659_, lean_object* v_bs_660_, lean_object* v_i_661_, lean_object* v_cs_662_){
_start:
{
uint8_t v___x_11796__boxed_663_; lean_object* v_res_664_; 
v___x_11796__boxed_663_ = lean_unbox(v___x_658_);
v_res_664_ = l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(v___x_11796__boxed_663_, v_as_659_, v_bs_660_, v_i_661_, v_cs_662_);
lean_dec_ref(v_bs_660_);
lean_dec_ref(v_as_659_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(lean_object* v_msgData_665_, lean_object* v___y_666_){
_start:
{
lean_object* v___x_668_; lean_object* v_env_669_; uint8_t v___x_670_; lean_object* v_env_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v_scopes_674_; lean_object* v___x_675_; lean_object* v_opts_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_668_ = lean_st_ref_get(v___y_666_);
v_env_669_ = lean_ctor_get(v___x_668_, 0);
lean_inc_ref(v_env_669_);
lean_dec(v___x_668_);
v___x_670_ = 0;
v_env_671_ = l_Lean_Environment_setRecordingDeps(v_env_669_, v___x_670_);
v___x_672_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_673_ = lean_st_ref_get(v___y_666_);
v_scopes_674_ = lean_ctor_get(v___x_673_, 2);
lean_inc(v_scopes_674_);
lean_dec(v___x_673_);
v___x_675_ = l_List_head_x21___redArg(v___x_672_, v_scopes_674_);
lean_dec(v_scopes_674_);
v_opts_676_ = lean_ctor_get(v___x_675_, 1);
lean_inc_ref(v_opts_676_);
lean_dec(v___x_675_);
v___x_677_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2);
v___x_678_ = lean_unsigned_to_nat(32u);
v___x_679_ = lean_mk_empty_array_with_capacity(v___x_678_);
lean_dec_ref(v___x_679_);
v___x_680_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5);
v___x_681_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_681_, 0, v_env_671_);
lean_ctor_set(v___x_681_, 1, v___x_677_);
lean_ctor_set(v___x_681_, 2, v___x_680_);
lean_ctor_set(v___x_681_, 3, v_opts_676_);
v___x_682_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v_msgData_665_);
v___x_683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_683_, 0, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg___boxed(lean_object* v_msgData_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(v_msgData_684_, v___y_685_);
lean_dec(v___y_685_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22(lean_object* v_x_695_, lean_object* v_x_696_){
_start:
{
if (!lean_is_scalar(v_x_696_))
{
lean_object* v_head_697_; lean_object* v_tail_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_720_; 
v_head_697_ = lean_ctor_get(v_x_696_, 0);
v_tail_698_ = lean_ctor_get(v_x_696_, 1);
v_isSharedCheck_720_ = !lean_is_exclusive(v_x_696_);
if (v_isSharedCheck_720_ == 0)
{
v___x_700_ = v_x_696_;
v_isShared_701_ = v_isSharedCheck_720_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_tail_698_);
lean_inc(v_head_697_);
lean_dec(v_x_696_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_720_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v_before_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_718_; 
v_before_702_ = lean_ctor_get(v_head_697_, 0);
v_isSharedCheck_718_ = !lean_is_exclusive(v_head_697_);
if (v_isSharedCheck_718_ == 0)
{
lean_object* v_unused_719_; 
v_unused_719_ = lean_ctor_get(v_head_697_, 1);
lean_dec(v_unused_719_);
v___x_704_ = v_head_697_;
v_isShared_705_ = v_isSharedCheck_718_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_before_702_);
lean_dec(v_head_697_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_718_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_706_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0));
if (v_isShared_705_ == 0)
{
lean_ctor_set_tag(v___x_704_, 8);
lean_ctor_set(v___x_704_, 1, v___x_706_);
lean_ctor_set(v___x_704_, 0, v_x_695_);
v___x_708_ = v___x_704_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_x_695_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v___x_706_);
v___x_708_ = v_reuseFailAlloc_717_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_709_; lean_object* v___x_711_; 
v___x_709_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__3));
if (v_isShared_701_ == 0)
{
lean_ctor_set_tag(v___x_700_, 8);
lean_ctor_set(v___x_700_, 1, v___x_709_);
lean_ctor_set(v___x_700_, 0, v___x_708_);
v___x_711_ = v___x_700_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_708_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v___x_709_);
v___x_711_ = v_reuseFailAlloc_716_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_712_ = l_Lean_MessageData_ofSyntax(v_before_702_);
v___x_713_ = l_Lean_indentD(v___x_712_);
v___x_714_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_711_);
lean_ctor_set(v___x_714_, 1, v___x_713_);
v_x_695_ = v___x_714_;
v_x_696_ = v_tail_698_;
goto _start;
}
}
}
}
}
else
{
return v_x_695_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(lean_object* v_msgData_726_, lean_object* v_macroStack_727_, lean_object* v___y_728_){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v_scopes_732_; lean_object* v___x_733_; lean_object* v_opts_734_; lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_730_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_731_ = lean_st_ref_get(v___y_728_);
v_scopes_732_ = lean_ctor_get(v___x_731_, 2);
lean_inc(v_scopes_732_);
lean_dec(v___x_731_);
v___x_733_ = l_List_head_x21___redArg(v___x_730_, v_scopes_732_);
lean_dec(v_scopes_732_);
v_opts_734_ = lean_ctor_get(v___x_733_, 1);
lean_inc_ref(v_opts_734_);
lean_dec(v___x_733_);
v___x_735_ = l_Lean_Elab_pp_macroStack;
v___x_736_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(v_opts_734_, v___x_735_);
lean_dec_ref(v_opts_734_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
lean_dec(v_macroStack_727_);
v___x_737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_737_, 0, v_msgData_726_);
return v___x_737_;
}
else
{
if (!lean_is_scalar(v_macroStack_727_))
{
lean_object* v_head_739_; lean_object* v_after_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_755_; 
v_head_739_ = lean_ctor_get(v_macroStack_727_, 0);
lean_inc(v_head_739_);
v_after_740_ = lean_ctor_get(v_head_739_, 1);
v_isSharedCheck_755_ = !lean_is_exclusive(v_head_739_);
if (v_isSharedCheck_755_ == 0)
{
lean_object* v_unused_756_; 
v_unused_756_ = lean_ctor_get(v_head_739_, 0);
lean_dec(v_unused_756_);
v___x_742_ = v_head_739_;
v_isShared_743_ = v_isSharedCheck_755_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_after_740_);
lean_dec(v_head_739_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_755_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_744_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0));
if (v_isShared_743_ == 0)
{
lean_ctor_set_tag(v___x_742_, 8);
lean_ctor_set(v___x_742_, 1, v___x_744_);
lean_ctor_set(v___x_742_, 0, v_msgData_726_);
v___x_746_ = v___x_742_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_msgData_726_);
lean_ctor_set(v_reuseFailAlloc_754_, 1, v___x_744_);
v___x_746_ = v_reuseFailAlloc_754_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v_msgData_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_747_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__2));
v___x_748_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_748_, 0, v___x_746_);
lean_ctor_set(v___x_748_, 1, v___x_747_);
v___x_749_ = l_Lean_MessageData_ofSyntax(v_after_740_);
v___x_750_ = l_Lean_indentD(v___x_749_);
v_msgData_751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_751_, 0, v___x_748_);
lean_ctor_set(v_msgData_751_, 1, v___x_750_);
v___x_752_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22(v_msgData_751_, v_macroStack_727_);
v___x_753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
return v___x_753_;
}
}
}
else
{
lean_object* v___x_738_; 
v___x_738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_738_, 0, v_msgData_726_);
return v___x_738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___boxed(lean_object* v_msgData_757_, lean_object* v_macroStack_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(v_msgData_757_, v_macroStack_758_, v___y_759_);
lean_dec(v___y_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(lean_object* v_msg_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_Elab_Command_getRef___redArg(v___y_763_);
if (lean_ptr_tag(v___x_766_) == 0)
{
lean_object* v_a_767_; lean_object* v_macroStack_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v_a_771_; lean_object* v___x_772_; lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_781_; 
v_a_767_ = lean_ctor_get(v___x_766_, 0);
lean_inc(v_a_767_);
lean_dec_ref_known(v___x_766_, 1);
v_macroStack_768_ = lean_ctor_get(v___y_763_, 4);
v___x_769_ = l_Lean_Elab_getBetterRef(v_a_767_, v_macroStack_768_);
lean_dec(v_a_767_);
v___x_770_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(v_msg_762_, v___y_764_);
v_a_771_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_771_);
lean_dec_ref(v___x_770_);
lean_inc(v_macroStack_768_);
v___x_772_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(v_a_771_, v_macroStack_768_, v___y_764_);
v_a_773_ = lean_ctor_get(v___x_772_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_781_ == 0)
{
v___x_775_ = v___x_772_;
v_isShared_776_ = v_isSharedCheck_781_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_dec(v___x_772_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_781_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_769_);
lean_ctor_set(v___x_777_, 1, v_a_773_);
if (v_isShared_776_ == 0)
{
lean_ctor_set_tag(v___x_775_, 1);
lean_ctor_set(v___x_775_, 0, v___x_777_);
v___x_779_ = v___x_775_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v___x_777_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
else
{
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
lean_dec_ref(v_msg_762_);
v_a_782_ = lean_ctor_get(v___x_766_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_766_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v___x_766_);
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
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg___boxed(lean_object* v_msg_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(v_msg_790_, v___y_791_, v___y_792_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(lean_object* v_ref_795_, lean_object* v_msg_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l_Lean_Elab_Command_getRef___redArg(v___y_797_);
if (lean_ptr_tag(v___x_800_) == 0)
{
lean_object* v_a_801_; lean_object* v_fileName_802_; lean_object* v_fileMap_803_; lean_object* v_currRecDepth_804_; lean_object* v_cmdPos_805_; lean_object* v_macroStack_806_; lean_object* v_quotContext_x3f_807_; lean_object* v_currMacroScope_808_; lean_object* v_snap_x3f_809_; lean_object* v_cancelTk_x3f_810_; uint8_t v_suppressElabErrors_811_; uint8_t v_checkDeprecated_812_; lean_object* v_ref_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v_a_801_ = lean_ctor_get(v___x_800_, 0);
lean_inc(v_a_801_);
lean_dec_ref_known(v___x_800_, 1);
v_fileName_802_ = lean_ctor_get(v___y_797_, 0);
v_fileMap_803_ = lean_ctor_get(v___y_797_, 1);
v_currRecDepth_804_ = lean_ctor_get(v___y_797_, 2);
v_cmdPos_805_ = lean_ctor_get(v___y_797_, 3);
v_macroStack_806_ = lean_ctor_get(v___y_797_, 4);
v_quotContext_x3f_807_ = lean_ctor_get(v___y_797_, 5);
v_currMacroScope_808_ = lean_ctor_get(v___y_797_, 6);
v_snap_x3f_809_ = lean_ctor_get(v___y_797_, 8);
v_cancelTk_x3f_810_ = lean_ctor_get(v___y_797_, 9);
v_suppressElabErrors_811_ = lean_ctor_get_uint8(v___y_797_, sizeof(void*)*10);
v_checkDeprecated_812_ = lean_ctor_get_uint8(v___y_797_, sizeof(void*)*10 + 1);
v_ref_813_ = l_Lean_replaceRef(v_ref_795_, v_a_801_);
lean_dec(v_a_801_);
lean_inc(v_cancelTk_x3f_810_);
lean_inc(v_snap_x3f_809_);
lean_inc(v_currMacroScope_808_);
lean_inc(v_quotContext_x3f_807_);
lean_inc(v_macroStack_806_);
lean_inc(v_cmdPos_805_);
lean_inc(v_currRecDepth_804_);
lean_inc_ref(v_fileMap_803_);
lean_inc_ref(v_fileName_802_);
v___x_814_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_814_, 0, v_fileName_802_);
lean_ctor_set(v___x_814_, 1, v_fileMap_803_);
lean_ctor_set(v___x_814_, 2, v_currRecDepth_804_);
lean_ctor_set(v___x_814_, 3, v_cmdPos_805_);
lean_ctor_set(v___x_814_, 4, v_macroStack_806_);
lean_ctor_set(v___x_814_, 5, v_quotContext_x3f_807_);
lean_ctor_set(v___x_814_, 6, v_currMacroScope_808_);
lean_ctor_set(v___x_814_, 7, v_ref_813_);
lean_ctor_set(v___x_814_, 8, v_snap_x3f_809_);
lean_ctor_set(v___x_814_, 9, v_cancelTk_x3f_810_);
lean_ctor_set_uint8(v___x_814_, sizeof(void*)*10, v_suppressElabErrors_811_);
lean_ctor_set_uint8(v___x_814_, sizeof(void*)*10 + 1, v_checkDeprecated_812_);
v___x_815_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(v_msg_796_, v___x_814_, v___y_798_);
lean_dec_ref_known(v___x_814_, 10);
return v___x_815_;
}
else
{
lean_object* v_a_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_823_; 
lean_dec_ref(v_msg_796_);
v_a_816_ = lean_ctor_get(v___x_800_, 0);
v_isSharedCheck_823_ = !lean_is_exclusive(v___x_800_);
if (v_isSharedCheck_823_ == 0)
{
v___x_818_ = v___x_800_;
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_a_816_);
lean_dec(v___x_800_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_821_; 
if (v_isShared_819_ == 0)
{
v___x_821_ = v___x_818_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_a_816_);
v___x_821_ = v_reuseFailAlloc_822_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
return v___x_821_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg___boxed(lean_object* v_ref_824_, lean_object* v_msg_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(v_ref_824_, v_msg_825_, v___y_826_, v___y_827_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v_ref_824_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(lean_object* v_x_830_, lean_object* v_x_831_){
_start:
{
if (!lean_is_scalar(v_x_831_))
{
lean_object* v_key_832_; lean_object* v_value_833_; lean_object* v_tail_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_857_; 
v_key_832_ = lean_ctor_get(v_x_831_, 0);
v_value_833_ = lean_ctor_get(v_x_831_, 1);
v_tail_834_ = lean_ctor_get(v_x_831_, 2);
v_isSharedCheck_857_ = !lean_is_exclusive(v_x_831_);
if (v_isSharedCheck_857_ == 0)
{
v___x_836_ = v_x_831_;
v_isShared_837_ = v_isSharedCheck_857_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_tail_834_);
lean_inc(v_value_833_);
lean_inc(v_key_832_);
lean_dec(v_x_831_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_857_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_838_; uint64_t v___x_839_; uint64_t v___x_840_; uint64_t v___x_841_; uint64_t v_fold_842_; uint64_t v___x_843_; uint64_t v___x_844_; uint64_t v___x_845_; size_t v___x_846_; size_t v___x_847_; size_t v___x_848_; size_t v___x_849_; size_t v___x_850_; lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_838_ = lean_array_get_size(v_x_830_);
v___x_839_ = l_Lean_Syntax_instHashableRange_hash(v_key_832_);
v___x_840_ = 32ULL;
v___x_841_ = lean_uint64_shift_right(v___x_839_, v___x_840_);
v_fold_842_ = lean_uint64_xor(v___x_839_, v___x_841_);
v___x_843_ = 16ULL;
v___x_844_ = lean_uint64_shift_right(v_fold_842_, v___x_843_);
v___x_845_ = lean_uint64_xor(v_fold_842_, v___x_844_);
v___x_846_ = lean_uint64_to_usize(v___x_845_);
v___x_847_ = lean_usize_of_nat(v___x_838_);
v___x_848_ = ((size_t)1ULL);
v___x_849_ = lean_usize_sub(v___x_847_, v___x_848_);
v___x_850_ = lean_usize_land(v___x_846_, v___x_849_);
v___x_851_ = lean_array_uget_borrowed(v_x_830_, v___x_850_);
lean_inc(v___x_851_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 2, v___x_851_);
v___x_853_ = v___x_836_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_key_832_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_value_833_);
lean_ctor_set(v_reuseFailAlloc_856_, 2, v___x_851_);
v___x_853_ = v_reuseFailAlloc_856_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
lean_object* v___x_854_; 
v___x_854_ = lean_array_uset(v_x_830_, v___x_850_, v___x_853_);
v_x_830_ = v___x_854_;
v_x_831_ = v_tail_834_;
goto _start;
}
}
}
else
{
return v_x_830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(lean_object* v_i_858_, lean_object* v_source_859_, lean_object* v_target_860_){
_start:
{
lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_861_ = lean_array_get_size(v_source_859_);
v___x_862_ = lean_nat_dec_lt(v_i_858_, v___x_861_);
if (v___x_862_ == 0)
{
lean_dec_ref(v_source_859_);
lean_dec(v_i_858_);
return v_target_860_;
}
else
{
lean_object* v_xs_863_; lean_object* v_es_864_; lean_object* v___x_865_; lean_object* v_source_866_; lean_object* v_target_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v_xs_863_ = lean_ensure_exclusive_array(v_source_859_);
v_es_864_ = lean_array_fget_borrowed(v_xs_863_, v_i_858_);
v___x_865_ = lean_box(0);
v_source_866_ = lean_array_fset_exclusive_no_dec(v_xs_863_, v_i_858_, v___x_865_);
v_target_867_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(v_target_860_, v_es_864_);
v___x_868_ = lean_unsigned_to_nat(1u);
v___x_869_ = lean_nat_add(v_i_858_, v___x_868_);
lean_dec(v_i_858_);
v_i_858_ = v___x_869_;
v_source_859_ = v_source_866_;
v_target_860_ = v_target_867_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(lean_object* v_data_871_){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v_nbuckets_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_872_ = lean_array_get_size(v_data_871_);
v___x_873_ = lean_unsigned_to_nat(2u);
v_nbuckets_874_ = lean_nat_mul(v___x_872_, v___x_873_);
v___x_875_ = lean_unsigned_to_nat(0u);
v___x_876_ = lean_box(0);
v___x_877_ = lean_mk_array(v_nbuckets_874_, v___x_876_);
v___x_878_ = lean_array_propagate_mark(v_data_871_, v___x_877_);
v___x_879_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(v___x_875_, v_data_871_, v___x_878_);
return v___x_879_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(lean_object* v_a_880_, lean_object* v_x_881_){
_start:
{
if (!lean_is_scalar(v_x_881_))
{
lean_object* v_key_883_; lean_object* v_tail_884_; uint8_t v___x_885_; 
v_key_883_ = lean_ctor_get(v_x_881_, 0);
v_tail_884_ = lean_ctor_get(v_x_881_, 2);
v___x_885_ = l_Lean_Syntax_instBEqRange_beq(v_key_883_, v_a_880_);
if (v___x_885_ == 0)
{
v_x_881_ = v_tail_884_;
goto _start;
}
else
{
return v___x_885_;
}
}
else
{
uint8_t v___x_882_; 
v___x_882_ = 0;
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg___boxed(lean_object* v_a_887_, lean_object* v_x_888_){
_start:
{
uint8_t v_res_889_; lean_object* v_r_890_; 
v_res_889_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(v_a_887_, v_x_888_);
lean_dec(v_x_888_);
lean_dec_ref(v_a_887_);
v_r_890_ = lean_box(v_res_889_);
return v_r_890_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(lean_object* v_a_891_, lean_object* v_b_892_, lean_object* v_x_893_){
_start:
{
if (!lean_is_scalar(v_x_893_))
{
lean_object* v_key_894_; lean_object* v_value_895_; lean_object* v_tail_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_908_; 
v_key_894_ = lean_ctor_get(v_x_893_, 0);
v_value_895_ = lean_ctor_get(v_x_893_, 1);
v_tail_896_ = lean_ctor_get(v_x_893_, 2);
v_isSharedCheck_908_ = !lean_is_exclusive(v_x_893_);
if (v_isSharedCheck_908_ == 0)
{
v___x_898_ = v_x_893_;
v_isShared_899_ = v_isSharedCheck_908_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_tail_896_);
lean_inc(v_value_895_);
lean_inc(v_key_894_);
lean_dec(v_x_893_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_908_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
uint8_t v___x_900_; 
v___x_900_ = l_Lean_Syntax_instBEqRange_beq(v_key_894_, v_a_891_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; lean_object* v___x_903_; 
v___x_901_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(v_a_891_, v_b_892_, v_tail_896_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 2, v___x_901_);
v___x_903_ = v___x_898_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_key_894_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_value_895_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v___x_901_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
else
{
lean_object* v___x_906_; 
lean_dec(v_value_895_);
lean_dec(v_key_894_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 1, v_b_892_);
lean_ctor_set(v___x_898_, 0, v_a_891_);
v___x_906_ = v___x_898_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_a_891_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_b_892_);
lean_ctor_set(v_reuseFailAlloc_907_, 2, v_tail_896_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
else
{
lean_dec(v_b_892_);
lean_dec_ref(v_a_891_);
return v_x_893_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(lean_object* v_m_909_, lean_object* v_a_910_, lean_object* v_b_911_){
_start:
{
lean_object* v_size_912_; lean_object* v_buckets_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_956_; 
v_size_912_ = lean_ctor_get(v_m_909_, 0);
v_buckets_913_ = lean_ctor_get(v_m_909_, 1);
v_isSharedCheck_956_ = !lean_is_exclusive(v_m_909_);
if (v_isSharedCheck_956_ == 0)
{
v___x_915_ = v_m_909_;
v_isShared_916_ = v_isSharedCheck_956_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_buckets_913_);
lean_inc(v_size_912_);
lean_dec(v_m_909_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_956_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_917_; uint64_t v___x_918_; uint64_t v___x_919_; uint64_t v___x_920_; uint64_t v_fold_921_; uint64_t v___x_922_; uint64_t v___x_923_; uint64_t v___x_924_; size_t v___x_925_; size_t v___x_926_; size_t v___x_927_; size_t v___x_928_; size_t v___x_929_; lean_object* v_bkt_930_; uint8_t v___x_931_; 
v___x_917_ = lean_array_get_size(v_buckets_913_);
v___x_918_ = l_Lean_Syntax_instHashableRange_hash(v_a_910_);
v___x_919_ = 32ULL;
v___x_920_ = lean_uint64_shift_right(v___x_918_, v___x_919_);
v_fold_921_ = lean_uint64_xor(v___x_918_, v___x_920_);
v___x_922_ = 16ULL;
v___x_923_ = lean_uint64_shift_right(v_fold_921_, v___x_922_);
v___x_924_ = lean_uint64_xor(v_fold_921_, v___x_923_);
v___x_925_ = lean_uint64_to_usize(v___x_924_);
v___x_926_ = lean_usize_of_nat(v___x_917_);
v___x_927_ = ((size_t)1ULL);
v___x_928_ = lean_usize_sub(v___x_926_, v___x_927_);
v___x_929_ = lean_usize_land(v___x_925_, v___x_928_);
v_bkt_930_ = lean_array_uget_borrowed(v_buckets_913_, v___x_929_);
v___x_931_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(v_a_910_, v_bkt_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v_size_x27_933_; lean_object* v___x_934_; lean_object* v_buckets_x27_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v_size_x27_933_ = lean_nat_add(v_size_912_, v___x_932_);
lean_dec(v_size_912_);
lean_inc(v_bkt_930_);
v___x_934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_934_, 0, v_a_910_);
lean_ctor_set(v___x_934_, 1, v_b_911_);
lean_ctor_set(v___x_934_, 2, v_bkt_930_);
v_buckets_x27_935_ = lean_array_uset(v_buckets_913_, v___x_929_, v___x_934_);
v___x_936_ = lean_unsigned_to_nat(4u);
v___x_937_ = lean_nat_mul(v_size_x27_933_, v___x_936_);
v___x_938_ = lean_unsigned_to_nat(3u);
v___x_939_ = lean_nat_div(v___x_937_, v___x_938_);
lean_dec(v___x_937_);
v___x_940_ = lean_array_get_size(v_buckets_x27_935_);
v___x_941_ = lean_nat_dec_le(v___x_939_, v___x_940_);
lean_dec(v___x_939_);
if (v___x_941_ == 0)
{
lean_object* v_val_942_; lean_object* v___x_944_; 
v_val_942_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(v_buckets_x27_935_);
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 1, v_val_942_);
lean_ctor_set(v___x_915_, 0, v_size_x27_933_);
v___x_944_ = v___x_915_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_size_x27_933_);
lean_ctor_set(v_reuseFailAlloc_945_, 1, v_val_942_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
else
{
lean_object* v___x_947_; 
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 1, v_buckets_x27_935_);
lean_ctor_set(v___x_915_, 0, v_size_x27_933_);
v___x_947_ = v___x_915_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_size_x27_933_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_buckets_x27_935_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
}
}
}
else
{
lean_object* v___x_949_; lean_object* v_buckets_x27_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_954_; 
lean_inc(v_bkt_930_);
v___x_949_ = lean_box(0);
v_buckets_x27_950_ = lean_array_uset(v_buckets_913_, v___x_929_, v___x_949_);
v___x_951_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(v_a_910_, v_b_911_, v_bkt_930_);
v___x_952_ = lean_array_uset(v_buckets_x27_950_, v___x_929_, v___x_951_);
if (v_isShared_916_ == 0)
{
lean_ctor_set(v___x_915_, 1, v___x_952_);
v___x_954_ = v___x_915_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_size_912_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v___x_952_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__1));
v___x_961_ = l_Lean_stringToMessageData(v___x_960_);
return v___x_961_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__3));
v___x_964_ = l_Lean_stringToMessageData(v___x_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1(lean_object* v___x_977_, lean_object* v_val_978_, uint8_t v___x_979_, lean_object* v_ci_980_, lean_object* v_info_981_, lean_object* v_x_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
if (lean_ptr_tag(v_info_981_) == 10)
{
lean_object* v_i_986_; lean_object* v_stx_987_; lean_object* v_value_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_1089_; 
v_i_986_ = lean_ctor_get(v_info_981_, 0);
lean_inc_ref(v_i_986_);
v_stx_987_ = lean_ctor_get(v_i_986_, 0);
v_value_988_ = lean_ctor_get(v_i_986_, 1);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_i_986_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_990_ = v_i_986_;
v_isShared_991_ = v_isSharedCheck_1089_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_value_988_);
lean_inc(v_stx_987_);
lean_dec(v_i_986_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_1089_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; 
v___x_992_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_988_, v___x_977_);
lean_dec(v_value_988_);
if (lean_obj_tag(v___x_992_) == 1)
{
lean_object* v_val_993_; lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1079_; 
v_val_993_ = lean_ctor_get(v___x_992_, 0);
v_isSharedCheck_1079_ = !lean_is_exclusive(v___x_992_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_995_ = v___x_992_;
v_isShared_996_ = v_isSharedCheck_1079_;
goto v_resetjp_994_;
}
else
{
lean_inc(v_val_993_);
lean_dec(v___x_992_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1079_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_Elab_Info_range_x3f(v_info_981_);
if (lean_obj_tag(v___x_997_) == 1)
{
lean_object* v_val_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1074_; 
v_val_998_ = lean_ctor_get(v___x_997_, 0);
v_isSharedCheck_1074_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1000_ = v___x_997_;
v_isShared_1001_ = v_isSharedCheck_1074_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_val_998_);
lean_dec(v___x_997_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1074_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v_maskAcc_1003_; lean_object* v___y_1014_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6));
lean_inc(v_stx_987_);
v___x_1062_ = l_Lean_Syntax_isOfKind(v_stx_987_, v___x_1061_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
v___x_1063_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8));
lean_inc(v_stx_987_);
v___x_1064_ = l_Lean_Syntax_isOfKind(v_stx_987_, v___x_1063_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1072_; 
lean_del_object(v___x_1000_);
lean_dec(v_val_998_);
lean_del_object(v___x_995_);
lean_dec(v_val_993_);
lean_del_object(v___x_990_);
lean_dec(v_stx_987_);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_info_981_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v_info_981_, 0);
lean_dec(v_unused_1073_);
v___x_1066_ = v_info_981_;
v_isShared_1067_ = v_isSharedCheck_1072_;
goto v_resetjp_1065_;
}
else
{
lean_dec(v_info_981_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1072_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1068_; lean_object* v___x_1070_; 
v___x_1068_ = lean_box(0);
if (v_isShared_1067_ == 0)
{
lean_ctor_set_tag(v___x_1066_, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1068_);
v___x_1070_ = v___x_1066_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v___x_1068_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
else
{
goto v___jp_1018_;
}
}
else
{
goto v___jp_1018_;
}
v___jp_1002_:
{
lean_object* v___x_1004_; lean_object* v___x_1006_; 
v___x_1004_ = lean_st_ref_take(v_val_978_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 1, v_maskAcc_1003_);
v___x_1006_ = v___x_990_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_stx_987_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v_maskAcc_1003_);
v___x_1006_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1010_; 
v___x_1007_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(v___x_1004_, v_val_998_, v___x_1006_);
v___x_1008_ = lean_st_ref_put(v_val_978_, v___x_1007_);
if (v_isShared_1001_ == 0)
{
lean_ctor_set_tag(v___x_1000_, 0);
lean_ctor_set(v___x_1000_, 0, v___x_1008_);
v___x_1010_ = v___x_1000_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1008_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
}
v___jp_1013_:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1015_ = lean_unsigned_to_nat(0u);
v___x_1016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__0));
v___x_1017_ = l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(v___x_979_, v_val_993_, v___y_1014_, v___x_1015_, v___x_1016_);
lean_dec_ref(v___y_1014_);
lean_dec(v_val_993_);
v_maskAcc_1003_ = v___x_1017_;
goto v___jp_1002_;
}
v___jp_1018_:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = lean_st_ref_get(v_val_978_);
v___x_1020_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(v___x_1019_, v_val_998_);
lean_dec(v___x_1019_);
if (lean_obj_tag(v___x_1020_) == 1)
{
lean_object* v_val_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1060_; 
v_val_1021_ = lean_ctor_get(v___x_1020_, 0);
v_isSharedCheck_1060_ = !lean_is_exclusive(v___x_1020_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1023_ = v___x_1020_;
v_isShared_1024_ = v_isSharedCheck_1060_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_val_1021_);
lean_dec(v___x_1020_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1060_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v_snd_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1058_; 
v_snd_1025_ = lean_ctor_get(v_val_1021_, 1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_val_1021_);
if (v_isSharedCheck_1058_ == 0)
{
lean_object* v_unused_1059_; 
v_unused_1059_ = lean_ctor_get(v_val_1021_, 0);
lean_dec(v_unused_1059_);
v___x_1027_ = v_val_1021_;
v_isShared_1028_ = v_isSharedCheck_1058_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_snd_1025_);
lean_dec(v_val_1021_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1058_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; 
v___x_1029_ = lean_array_get_size(v_val_993_);
v___x_1030_ = lean_array_get_size(v_snd_1025_);
v___x_1031_ = lean_nat_dec_eq(v___x_1029_, v___x_1030_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1056_; 
v___x_1032_ = l_Lean_Elab_Info_stx(v_info_981_);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_info_981_);
if (v_isSharedCheck_1056_ == 0)
{
lean_object* v_unused_1057_; 
v_unused_1057_ = lean_ctor_get(v_info_981_, 0);
lean_dec(v_unused_1057_);
v___x_1034_ = v_info_981_;
v_isShared_1035_ = v_isSharedCheck_1056_;
goto v_resetjp_1033_;
}
else
{
lean_dec(v_info_981_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1056_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1039_; 
v___x_1036_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2);
v___x_1037_ = l_Nat_reprFast(v___x_1030_);
if (v_isShared_1024_ == 0)
{
lean_ctor_set_tag(v___x_1023_, 3);
lean_ctor_set(v___x_1023_, 0, v___x_1037_);
v___x_1039_ = v___x_1023_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v___x_1037_);
v___x_1039_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
lean_object* v___x_1041_; 
if (v_isShared_996_ == 0)
{
lean_ctor_set_tag(v___x_995_, 0);
lean_ctor_set(v___x_995_, 0, v___x_1039_);
v___x_1041_ = v___x_995_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_1039_);
v___x_1041_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
lean_object* v___x_1043_; 
if (v_isShared_1028_ == 0)
{
lean_ctor_set_tag(v___x_1027_, 8);
lean_ctor_set(v___x_1027_, 1, v___x_1041_);
lean_ctor_set(v___x_1027_, 0, v___x_1036_);
v___x_1043_ = v___x_1027_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1036_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1048_; 
v___x_1044_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4);
v___x_1045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1043_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = l_Nat_reprFast(v___x_1029_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set_tag(v___x_1034_, 3);
lean_ctor_set(v___x_1034_, 0, v___x_1046_);
v___x_1048_ = v___x_1034_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1046_);
v___x_1048_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
v___x_1050_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1045_);
lean_ctor_set(v___x_1050_, 1, v___x_1049_);
v___x_1051_ = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(v___x_1032_, v___x_1050_, v___y_983_, v___y_984_);
lean_dec(v___x_1032_);
if (lean_ptr_tag(v___x_1051_) == 0)
{
lean_dec_ref_known(v___x_1051_, 1);
v___y_1014_ = v_snd_1025_;
goto v___jp_1013_;
}
else
{
lean_dec(v_snd_1025_);
lean_del_object(v___x_1000_);
lean_dec(v_val_998_);
lean_dec(v_val_993_);
lean_del_object(v___x_990_);
lean_dec(v_stx_987_);
return v___x_1051_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_1027_);
lean_del_object(v___x_1023_);
lean_del_object(v___x_995_);
lean_dec_ref_known(v_info_981_, 1);
v___y_1014_ = v_snd_1025_;
goto v___jp_1013_;
}
}
}
}
else
{
lean_dec(v___x_1020_);
lean_del_object(v___x_995_);
lean_dec_ref_known(v_info_981_, 1);
v_maskAcc_1003_ = v_val_993_;
goto v___jp_1002_;
}
}
}
}
else
{
lean_object* v___x_1075_; lean_object* v___x_1077_; 
lean_dec(v___x_997_);
lean_dec(v_val_993_);
lean_del_object(v___x_990_);
lean_dec(v_stx_987_);
lean_dec_ref_known(v_info_981_, 1);
v___x_1075_ = lean_box(0);
if (v_isShared_996_ == 0)
{
lean_ctor_set_tag(v___x_995_, 0);
lean_ctor_set(v___x_995_, 0, v___x_1075_);
v___x_1077_ = v___x_995_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_1075_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
}
else
{
lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1087_; 
lean_dec(v___x_992_);
lean_del_object(v___x_990_);
lean_dec(v_stx_987_);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_info_981_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; 
v_unused_1088_ = lean_ctor_get(v_info_981_, 0);
lean_dec(v_unused_1088_);
v___x_1081_ = v_info_981_;
v_isShared_1082_ = v_isSharedCheck_1087_;
goto v_resetjp_1080_;
}
else
{
lean_dec(v_info_981_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1087_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1083_; lean_object* v___x_1085_; 
v___x_1083_ = lean_box(0);
if (v_isShared_1082_ == 0)
{
lean_ctor_set_tag(v___x_1081_, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1083_);
v___x_1085_ = v___x_1081_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v___x_1083_);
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
else
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
lean_dec_ref(v_info_981_);
v___x_1090_ = lean_box(0);
v___x_1091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1090_);
return v___x_1091_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___boxed(lean_object* v___x_1092_, lean_object* v_val_1093_, lean_object* v___x_1094_, lean_object* v_ci_1095_, lean_object* v_info_1096_, lean_object* v_x_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
uint8_t v___x_12374__boxed_1101_; lean_object* v_res_1102_; 
v___x_12374__boxed_1101_ = lean_unbox(v___x_1094_);
v_res_1102_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1(v___x_1092_, v_val_1093_, v___x_12374__boxed_1101_, v_ci_1095_, v_info_1096_, v_x_1097_, v___y_1098_, v___y_1099_);
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec_ref(v_x_1097_);
lean_dec_ref(v_ci_1095_);
lean_dec(v_val_1093_);
lean_dec(v___x_1092_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0(uint8_t v___x_1103_, lean_object* v_x_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = lean_box(v___x_1103_);
v___x_1111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0___boxed(lean_object* v___x_1112_, lean_object* v_x_1113_, lean_object* v_x_1114_, lean_object* v_x_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
uint8_t v___x_12622__boxed_1119_; lean_object* v_res_1120_; 
v___x_12622__boxed_1119_ = lean_unbox(v___x_1112_);
v_res_1120_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0(v___x_12622__boxed_1119_, v_x_1113_, v_x_1114_, v_x_1115_, v___y_1116_, v___y_1117_);
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec_ref(v_x_1115_);
lean_dec_ref(v_x_1114_);
lean_dec_ref(v_x_1113_);
return v_res_1120_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0(void){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_instMonadEIO___redArg();
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(lean_object* v_msg_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v_toApplicative_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1161_; 
v___x_1128_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0);
v___x_1129_ = l_StateRefT_x27_instMonad___redArg(v___x_1128_);
v_toApplicative_1130_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1161_ == 0)
{
lean_object* v_unused_1162_; 
v_unused_1162_ = lean_ctor_get(v___x_1129_, 1);
lean_dec(v_unused_1162_);
v___x_1132_ = v___x_1129_;
v_isShared_1133_ = v_isSharedCheck_1161_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_toApplicative_1130_);
lean_dec(v___x_1129_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1161_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v_toFunctor_1134_; lean_object* v_toSeq_1135_; lean_object* v_toSeqLeft_1136_; lean_object* v_toSeqRight_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1159_; 
v_toFunctor_1134_ = lean_ctor_get(v_toApplicative_1130_, 0);
v_toSeq_1135_ = lean_ctor_get(v_toApplicative_1130_, 2);
v_toSeqLeft_1136_ = lean_ctor_get(v_toApplicative_1130_, 3);
v_toSeqRight_1137_ = lean_ctor_get(v_toApplicative_1130_, 4);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_toApplicative_1130_);
if (v_isSharedCheck_1159_ == 0)
{
lean_object* v_unused_1160_; 
v_unused_1160_ = lean_ctor_get(v_toApplicative_1130_, 1);
lean_dec(v_unused_1160_);
v___x_1139_ = v_toApplicative_1130_;
v_isShared_1140_ = v_isSharedCheck_1159_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_toSeqRight_1137_);
lean_inc(v_toSeqLeft_1136_);
lean_inc(v_toSeq_1135_);
lean_inc(v_toFunctor_1134_);
lean_dec(v_toApplicative_1130_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1159_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___f_1141_; lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___f_1144_; lean_object* v___x_1145_; lean_object* v___f_1146_; lean_object* v___f_1147_; lean_object* v___f_1148_; lean_object* v___x_1150_; 
v___f_1141_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1));
v___f_1142_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2));
lean_inc_ref(v_toFunctor_1134_);
v___f_1143_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1143_, 0, v_toFunctor_1134_);
v___f_1144_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1144_, 0, v_toFunctor_1134_);
v___x_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___f_1143_);
lean_ctor_set(v___x_1145_, 1, v___f_1144_);
v___f_1146_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1146_, 0, v_toSeqRight_1137_);
v___f_1147_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1147_, 0, v_toSeqLeft_1136_);
v___f_1148_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1148_, 0, v_toSeq_1135_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___f_1146_);
lean_ctor_set(v___x_1139_, 3, v___f_1147_);
lean_ctor_set(v___x_1139_, 2, v___f_1148_);
lean_ctor_set(v___x_1139_, 1, v___f_1141_);
lean_ctor_set(v___x_1139_, 0, v___x_1145_);
v___x_1150_ = v___x_1139_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v___x_1145_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v___f_1141_);
lean_ctor_set(v_reuseFailAlloc_1158_, 2, v___f_1148_);
lean_ctor_set(v_reuseFailAlloc_1158_, 3, v___f_1147_);
lean_ctor_set(v_reuseFailAlloc_1158_, 4, v___f_1146_);
v___x_1150_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
lean_object* v___x_1152_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 1, v___f_1142_);
lean_ctor_set(v___x_1132_, 0, v___x_1150_);
v___x_1152_ = v___x_1132_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v___f_1142_);
v___x_1152_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_9133__overap_1155_; lean_object* v___x_1156_; 
v___x_1153_ = lean_box(0);
v___x_1154_ = l_instInhabitedOfMonad___redArg(v___x_1152_, v___x_1153_);
v___x_9133__overap_1155_ = lean_panic_fn_borrowed(v___x_1154_, v_msg_1124_);
lean_dec(v___x_1154_);
lean_inc(v___y_1126_);
lean_inc_ref(v___y_1125_);
v___x_1156_ = lean_apply_3(v___x_9133__overap_1155_, v___y_1125_, v___y_1126_, lean_box(0));
return v___x_1156_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___boxed(lean_object* v_msg_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(v_msg_1163_, v___y_1164_, v___y_1165_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
return v_res_1167_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1171_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__2));
v___x_1172_ = lean_unsigned_to_nat(23u);
v___x_1173_ = lean_unsigned_to_nat(81u);
v___x_1174_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__1));
v___x_1175_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__0));
v___x_1176_ = l_mkPanicMessageWithDecl(v___x_1175_, v___x_1174_, v___x_1173_, v___x_1172_, v___x_1171_);
return v___x_1176_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0(void){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(lean_object* v_preNode_1178_, lean_object* v_postNode_1179_, lean_object* v___x_1180_, lean_object* v_x_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
if (lean_ptr_tag(v_x_1181_) == 0)
{
lean_object* v_cs_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1199_; 
v_cs_1185_ = lean_ctor_get(v_x_1181_, 0);
v_isSharedCheck_1199_ = !lean_is_exclusive(v_x_1181_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1187_ = v_x_1181_;
v_isShared_1188_ = v_isSharedCheck_1199_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_cs_1185_);
lean_dec(v_x_1181_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1199_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; uint8_t v___x_1192_; 
v___x_1189_ = lean_unsigned_to_nat(0u);
v___x_1190_ = lean_array_get_size(v_cs_1185_);
v___x_1191_ = lean_box(0);
v___x_1192_ = lean_nat_dec_lt(v___x_1189_, v___x_1190_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1194_; 
lean_dec_ref(v_cs_1185_);
lean_dec(v___x_1180_);
lean_dec_ref(v_postNode_1179_);
lean_dec_ref(v_preNode_1178_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 0, v___x_1191_);
v___x_1194_ = v___x_1187_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v___x_1191_);
v___x_1194_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
return v___x_1194_;
}
}
else
{
size_t v___x_1196_; size_t v___x_1197_; lean_object* v___x_1198_; 
lean_del_object(v___x_1187_);
v___x_1196_ = ((size_t)0ULL);
v___x_1197_ = lean_usize_of_nat(v___x_1190_);
v___x_1198_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(v_preNode_1178_, v_postNode_1179_, v___x_1180_, v_cs_1185_, v___x_1196_, v___x_1197_, v___x_1191_, v___y_1182_, v___y_1183_);
lean_dec_ref(v_cs_1185_);
return v___x_1198_;
}
}
}
else
{
lean_object* v_vs_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1214_; 
v_vs_1200_ = lean_ctor_get(v_x_1181_, 0);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_x_1181_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1202_ = v_x_1181_;
v_isShared_1203_ = v_isSharedCheck_1214_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_vs_1200_);
lean_dec(v_x_1181_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1214_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; uint8_t v___x_1207_; 
v___x_1204_ = lean_unsigned_to_nat(0u);
v___x_1205_ = lean_array_get_size(v_vs_1200_);
v___x_1206_ = lean_box(0);
v___x_1207_ = lean_nat_dec_lt(v___x_1204_, v___x_1205_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1209_; 
lean_dec_ref(v_vs_1200_);
lean_dec(v___x_1180_);
lean_dec_ref(v_postNode_1179_);
lean_dec_ref(v_preNode_1178_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set_tag(v___x_1202_, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1206_);
v___x_1209_ = v___x_1202_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1206_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
else
{
size_t v___x_1211_; size_t v___x_1212_; lean_object* v___x_1213_; 
lean_del_object(v___x_1202_);
v___x_1211_ = ((size_t)0ULL);
v___x_1212_ = lean_usize_of_nat(v___x_1205_);
v___x_1213_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1178_, v_postNode_1179_, v___x_1180_, v_vs_1200_, v___x_1211_, v___x_1212_, v___x_1206_, v___y_1182_, v___y_1183_);
lean_dec_ref(v_vs_1200_);
return v___x_1213_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(lean_object* v_preNode_1215_, lean_object* v_postNode_1216_, lean_object* v___x_1217_, lean_object* v_as_1218_, size_t v_i_1219_, size_t v_stop_1220_, lean_object* v_b_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
uint8_t v___x_1225_; 
v___x_1225_ = lean_usize_dec_eq(v_i_1219_, v_stop_1220_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = lean_array_uget_borrowed(v_as_1218_, v_i_1219_);
lean_inc(v___x_1226_);
lean_inc(v___x_1217_);
lean_inc_ref(v_postNode_1216_);
lean_inc_ref(v_preNode_1215_);
v___x_1227_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(v_preNode_1215_, v_postNode_1216_, v___x_1217_, v___x_1226_, v___y_1222_, v___y_1223_);
if (lean_ptr_tag(v___x_1227_) == 0)
{
lean_object* v_a_1228_; size_t v___x_1229_; size_t v___x_1230_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_a_1228_);
lean_dec_ref_known(v___x_1227_, 1);
v___x_1229_ = ((size_t)1ULL);
v___x_1230_ = lean_usize_add(v_i_1219_, v___x_1229_);
v_i_1219_ = v___x_1230_;
v_b_1221_ = v_a_1228_;
goto _start;
}
else
{
lean_dec(v___x_1217_);
lean_dec_ref(v_postNode_1216_);
lean_dec_ref(v_preNode_1215_);
return v___x_1227_;
}
}
else
{
lean_object* v___x_1232_; 
lean_dec(v___x_1217_);
lean_dec_ref(v_postNode_1216_);
lean_dec_ref(v_preNode_1215_);
v___x_1232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1232_, 0, v_b_1221_);
return v___x_1232_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(lean_object* v_preNode_1233_, lean_object* v_postNode_1234_, lean_object* v___x_1235_, lean_object* v_x_1236_, size_t v_x_1237_, size_t v_x_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
if (lean_ptr_tag(v_x_1236_) == 0)
{
lean_object* v_cs_1242_; lean_object* v___x_1243_; size_t v___x_1244_; lean_object* v_j_1245_; lean_object* v___x_1246_; size_t v___x_1247_; size_t v___x_1248_; size_t v___x_1249_; size_t v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; lean_object* v___x_1253_; 
v_cs_1242_ = lean_ctor_get(v_x_1236_, 0);
lean_inc_ref(v_cs_1242_);
lean_dec_ref_known(v_x_1236_, 1);
v___x_1243_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0);
v___x_1244_ = lean_usize_shift_right(v_x_1237_, v_x_1238_);
v_j_1245_ = lean_usize_to_nat(v___x_1244_);
v___x_1246_ = lean_array_get_borrowed(v___x_1243_, v_cs_1242_, v_j_1245_);
v___x_1247_ = ((size_t)1ULL);
v___x_1248_ = lean_usize_shift_left(v___x_1247_, v_x_1238_);
v___x_1249_ = lean_usize_sub(v___x_1248_, v___x_1247_);
v___x_1250_ = lean_usize_land(v_x_1237_, v___x_1249_);
v___x_1251_ = ((size_t)5ULL);
v___x_1252_ = lean_usize_sub(v_x_1238_, v___x_1251_);
lean_inc(v___x_1246_);
lean_inc(v___x_1235_);
lean_inc_ref(v_postNode_1234_);
lean_inc_ref(v_preNode_1233_);
v___x_1253_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(v_preNode_1233_, v_postNode_1234_, v___x_1235_, v___x_1246_, v___x_1250_, v___x_1252_, v___y_1239_, v___y_1240_);
if (lean_ptr_tag(v___x_1253_) == 0)
{
lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1268_; 
v_isSharedCheck_1268_ = !lean_is_exclusive(v___x_1253_);
if (v_isSharedCheck_1268_ == 0)
{
lean_object* v_unused_1269_; 
v_unused_1269_ = lean_ctor_get(v___x_1253_, 0);
lean_dec(v_unused_1269_);
v___x_1255_ = v___x_1253_;
v_isShared_1256_ = v_isSharedCheck_1268_;
goto v_resetjp_1254_;
}
else
{
lean_dec(v___x_1253_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1268_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v___x_1257_ = lean_unsigned_to_nat(1u);
v___x_1258_ = lean_nat_add(v_j_1245_, v___x_1257_);
lean_dec(v_j_1245_);
v___x_1259_ = lean_array_get_size(v_cs_1242_);
v___x_1260_ = lean_box(0);
v___x_1261_ = lean_nat_dec_lt(v___x_1258_, v___x_1259_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1263_; 
lean_dec(v___x_1258_);
lean_dec_ref(v_cs_1242_);
lean_dec(v___x_1235_);
lean_dec_ref(v_postNode_1234_);
lean_dec_ref(v_preNode_1233_);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 0, v___x_1260_);
v___x_1263_ = v___x_1255_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v___x_1260_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
else
{
size_t v___x_1265_; size_t v___x_1266_; lean_object* v___x_1267_; 
lean_del_object(v___x_1255_);
v___x_1265_ = lean_usize_of_nat(v___x_1258_);
lean_dec(v___x_1258_);
v___x_1266_ = lean_usize_of_nat(v___x_1259_);
v___x_1267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(v_preNode_1233_, v_postNode_1234_, v___x_1235_, v_cs_1242_, v___x_1265_, v___x_1266_, v___x_1260_, v___y_1239_, v___y_1240_);
lean_dec_ref(v_cs_1242_);
return v___x_1267_;
}
}
}
else
{
lean_dec(v_j_1245_);
lean_dec_ref(v_cs_1242_);
lean_dec(v___x_1235_);
lean_dec_ref(v_postNode_1234_);
lean_dec_ref(v_preNode_1233_);
return v___x_1253_;
}
}
else
{
lean_object* v_vs_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1284_; 
v_vs_1270_ = lean_ctor_get(v_x_1236_, 0);
v_isSharedCheck_1284_ = !lean_is_exclusive(v_x_1236_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1272_ = v_x_1236_;
v_isShared_1273_ = v_isSharedCheck_1284_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_vs_1270_);
lean_dec(v_x_1236_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1284_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v___x_1274_ = lean_usize_to_nat(v_x_1237_);
v___x_1275_ = lean_array_get_size(v_vs_1270_);
v___x_1276_ = lean_box(0);
v___x_1277_ = lean_nat_dec_lt(v___x_1274_, v___x_1275_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1279_; 
lean_dec(v___x_1274_);
lean_dec_ref(v_vs_1270_);
lean_dec(v___x_1235_);
lean_dec_ref(v_postNode_1234_);
lean_dec_ref(v_preNode_1233_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set_tag(v___x_1272_, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1276_);
v___x_1279_ = v___x_1272_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v___x_1276_);
v___x_1279_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
return v___x_1279_;
}
}
else
{
size_t v___x_1281_; size_t v___x_1282_; lean_object* v___x_1283_; 
lean_del_object(v___x_1272_);
v___x_1281_ = lean_usize_of_nat(v___x_1274_);
lean_dec(v___x_1274_);
v___x_1282_ = lean_usize_of_nat(v___x_1275_);
v___x_1283_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1233_, v_postNode_1234_, v___x_1235_, v_vs_1270_, v___x_1281_, v___x_1282_, v___x_1276_, v___y_1239_, v___y_1240_);
lean_dec_ref(v_vs_1270_);
return v___x_1283_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(lean_object* v_preNode_1285_, lean_object* v_postNode_1286_, lean_object* v___x_1287_, lean_object* v_t_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v_root_1292_; lean_object* v_tail_1293_; lean_object* v___x_1294_; 
v_root_1292_ = lean_ctor_get(v_t_1288_, 0);
lean_inc_ref(v_root_1292_);
v_tail_1293_ = lean_ctor_get(v_t_1288_, 1);
lean_inc_ref(v_tail_1293_);
lean_dec_ref(v_t_1288_);
lean_inc(v___x_1287_);
lean_inc_ref(v_postNode_1286_);
lean_inc_ref(v_preNode_1285_);
v___x_1294_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(v_preNode_1285_, v_postNode_1286_, v___x_1287_, v_root_1292_, v___y_1289_, v___y_1290_);
if (lean_ptr_tag(v___x_1294_) == 0)
{
lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1308_; 
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1294_);
if (v_isSharedCheck_1308_ == 0)
{
lean_object* v_unused_1309_; 
v_unused_1309_ = lean_ctor_get(v___x_1294_, 0);
lean_dec(v_unused_1309_);
v___x_1296_ = v___x_1294_;
v_isShared_1297_ = v_isSharedCheck_1308_;
goto v_resetjp_1295_;
}
else
{
lean_dec(v___x_1294_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1308_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1298_ = lean_unsigned_to_nat(0u);
v___x_1299_ = lean_array_get_size(v_tail_1293_);
v___x_1300_ = lean_box(0);
v___x_1301_ = lean_nat_dec_lt(v___x_1298_, v___x_1299_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1303_; 
lean_dec_ref(v_tail_1293_);
lean_dec(v___x_1287_);
lean_dec_ref(v_postNode_1286_);
lean_dec_ref(v_preNode_1285_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 0, v___x_1300_);
v___x_1303_ = v___x_1296_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v___x_1300_);
v___x_1303_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
return v___x_1303_;
}
}
else
{
size_t v___x_1305_; size_t v___x_1306_; lean_object* v___x_1307_; 
lean_del_object(v___x_1296_);
v___x_1305_ = ((size_t)0ULL);
v___x_1306_ = lean_usize_of_nat(v___x_1299_);
v___x_1307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1285_, v_postNode_1286_, v___x_1287_, v_tail_1293_, v___x_1305_, v___x_1306_, v___x_1300_, v___y_1289_, v___y_1290_);
lean_dec_ref(v_tail_1293_);
return v___x_1307_;
}
}
}
else
{
lean_dec_ref(v_tail_1293_);
lean_dec(v___x_1287_);
lean_dec_ref(v_postNode_1286_);
lean_dec_ref(v_preNode_1285_);
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(lean_object* v_preNode_1310_, lean_object* v_postNode_1311_, lean_object* v___x_1312_, lean_object* v_t_1313_, lean_object* v_start_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
lean_object* v___x_1318_; uint8_t v___x_1319_; 
v___x_1318_ = lean_unsigned_to_nat(0u);
v___x_1319_ = lean_nat_dec_eq(v_start_1314_, v___x_1318_);
if (v___x_1319_ == 0)
{
lean_object* v_root_1320_; lean_object* v_tail_1321_; size_t v_shift_1322_; lean_object* v_tailOff_1323_; uint8_t v___x_1324_; 
v_root_1320_ = lean_ctor_get(v_t_1313_, 0);
lean_inc_ref(v_root_1320_);
v_tail_1321_ = lean_ctor_get(v_t_1313_, 1);
lean_inc_ref(v_tail_1321_);
v_shift_1322_ = lean_ctor_get_usize(v_t_1313_, 4);
v_tailOff_1323_ = lean_ctor_get(v_t_1313_, 3);
lean_inc(v_tailOff_1323_);
lean_dec_ref(v_t_1313_);
v___x_1324_ = lean_nat_dec_le(v_tailOff_1323_, v_start_1314_);
if (v___x_1324_ == 0)
{
size_t v___x_1325_; lean_object* v___x_1326_; 
lean_dec(v_tailOff_1323_);
v___x_1325_ = lean_usize_of_nat(v_start_1314_);
lean_inc(v___x_1312_);
lean_inc_ref(v_postNode_1311_);
lean_inc_ref(v_preNode_1310_);
v___x_1326_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(v_preNode_1310_, v_postNode_1311_, v___x_1312_, v_root_1320_, v___x_1325_, v_shift_1322_, v___y_1315_, v___y_1316_);
if (lean_ptr_tag(v___x_1326_) == 0)
{
lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1339_; 
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1339_ == 0)
{
lean_object* v_unused_1340_; 
v_unused_1340_ = lean_ctor_get(v___x_1326_, 0);
lean_dec(v_unused_1340_);
v___x_1328_ = v___x_1326_;
v_isShared_1329_ = v_isSharedCheck_1339_;
goto v_resetjp_1327_;
}
else
{
lean_dec(v___x_1326_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1339_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1330_ = lean_array_get_size(v_tail_1321_);
v___x_1331_ = lean_box(0);
v___x_1332_ = lean_nat_dec_lt(v___x_1318_, v___x_1330_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1334_; 
lean_dec_ref(v_tail_1321_);
lean_dec(v___x_1312_);
lean_dec_ref(v_postNode_1311_);
lean_dec_ref(v_preNode_1310_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 0, v___x_1331_);
v___x_1334_ = v___x_1328_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v___x_1331_);
v___x_1334_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
return v___x_1334_;
}
}
else
{
size_t v___x_1336_; size_t v___x_1337_; lean_object* v___x_1338_; 
lean_del_object(v___x_1328_);
v___x_1336_ = ((size_t)0ULL);
v___x_1337_ = lean_usize_of_nat(v___x_1330_);
v___x_1338_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1310_, v_postNode_1311_, v___x_1312_, v_tail_1321_, v___x_1336_, v___x_1337_, v___x_1331_, v___y_1315_, v___y_1316_);
lean_dec_ref(v_tail_1321_);
return v___x_1338_;
}
}
}
else
{
lean_dec_ref(v_tail_1321_);
lean_dec(v___x_1312_);
lean_dec_ref(v_postNode_1311_);
lean_dec_ref(v_preNode_1310_);
return v___x_1326_;
}
}
else
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; uint8_t v___x_1344_; 
lean_dec_ref(v_root_1320_);
v___x_1341_ = lean_nat_sub(v_start_1314_, v_tailOff_1323_);
lean_dec(v_tailOff_1323_);
v___x_1342_ = lean_array_get_size(v_tail_1321_);
v___x_1343_ = lean_box(0);
v___x_1344_ = lean_nat_dec_lt(v___x_1341_, v___x_1342_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; 
lean_dec(v___x_1341_);
lean_dec_ref(v_tail_1321_);
lean_dec(v___x_1312_);
lean_dec_ref(v_postNode_1311_);
lean_dec_ref(v_preNode_1310_);
v___x_1345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1343_);
return v___x_1345_;
}
else
{
size_t v___x_1346_; size_t v___x_1347_; lean_object* v___x_1348_; 
v___x_1346_ = lean_usize_of_nat(v___x_1341_);
lean_dec(v___x_1341_);
v___x_1347_ = lean_usize_of_nat(v___x_1342_);
v___x_1348_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1310_, v_postNode_1311_, v___x_1312_, v_tail_1321_, v___x_1346_, v___x_1347_, v___x_1343_, v___y_1315_, v___y_1316_);
lean_dec_ref(v_tail_1321_);
return v___x_1348_;
}
}
}
else
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(v_preNode_1310_, v_postNode_1311_, v___x_1312_, v_t_1313_, v___y_1315_, v___y_1316_);
return v___x_1349_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(lean_object* v_preNode_1350_, lean_object* v_postNode_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
switch(lean_ptr_tag(v_a_1353_))
{
case 0:
{
lean_object* v_i_1357_; lean_object* v_t_1358_; lean_object* v___x_1359_; 
v_i_1357_ = lean_ctor_get(v_a_1353_, 0);
lean_inc_ref(v_i_1357_);
v_t_1358_ = lean_ctor_get(v_a_1353_, 1);
lean_inc_ref(v_t_1358_);
lean_dec_ref_known(v_a_1353_, 2);
v___x_1359_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1357_, v_a_1352_);
v_a_1352_ = v___x_1359_;
v_a_1353_ = v_t_1358_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_1352_))
{
lean_object* v_i_1363_; lean_object* v_children_1364_; lean_object* v_val_1365_; lean_object* v___x_1366_; 
v_i_1363_ = lean_ctor_get(v_a_1353_, 0);
lean_inc_ref_n(v_i_1363_, 2);
v_children_1364_ = lean_ctor_get(v_a_1353_, 1);
lean_inc_ref_n(v_children_1364_, 2);
lean_dec_ref_known(v_a_1353_, 2);
v_val_1365_ = lean_ctor_get(v_a_1352_, 0);
lean_inc_n(v_val_1365_, 2);
lean_inc_ref(v_preNode_1350_);
lean_inc(v___y_1355_);
lean_inc_ref(v___y_1354_);
v___x_1366_ = lean_apply_6(v_preNode_1350_, v_val_1365_, v_i_1363_, v_children_1364_, v___y_1354_, v___y_1355_, lean_box(0));
if (lean_ptr_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; uint8_t v___x_1368_; 
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1367_);
lean_dec_ref_known(v___x_1366_, 1);
v___x_1368_ = lean_unbox(v_a_1367_);
lean_dec(v_a_1367_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; 
lean_dec_ref_known(v_a_1352_, 1);
lean_dec_ref(v_preNode_1350_);
lean_inc(v___y_1355_);
lean_inc_ref(v___y_1354_);
v___x_1369_ = lean_apply_6(v_postNode_1351_, v_val_1365_, v_i_1363_, v_children_1364_, v___y_1354_, v___y_1355_, lean_box(0));
return v___x_1369_;
}
else
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1370_ = l_Lean_Elab_Info_updateContext_x3f(v_a_1352_, v_i_1363_);
v___x_1371_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_children_1364_);
lean_inc_ref(v_postNode_1351_);
v___x_1372_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(v_preNode_1350_, v_postNode_1351_, v___x_1370_, v_children_1364_, v___x_1371_, v___y_1354_, v___y_1355_);
if (lean_ptr_tag(v___x_1372_) == 0)
{
lean_object* v___x_1373_; 
lean_dec_ref_known(v___x_1372_, 1);
lean_inc(v___y_1355_);
lean_inc_ref(v___y_1354_);
v___x_1373_ = lean_apply_6(v_postNode_1351_, v_val_1365_, v_i_1363_, v_children_1364_, v___y_1354_, v___y_1355_, lean_box(0));
return v___x_1373_;
}
else
{
lean_dec(v_val_1365_);
lean_dec_ref(v_children_1364_);
lean_dec_ref(v_i_1363_);
lean_dec_ref(v_postNode_1351_);
return v___x_1372_;
}
}
}
else
{
lean_object* v_a_1374_; lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1381_; 
lean_dec(v_val_1365_);
lean_dec_ref(v_children_1364_);
lean_dec_ref_known(v_a_1352_, 1);
lean_dec_ref(v_i_1363_);
lean_dec_ref(v_postNode_1351_);
lean_dec_ref(v_preNode_1350_);
v_a_1374_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1381_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1381_ == 0)
{
v___x_1376_ = v___x_1366_;
v_isShared_1377_ = v_isSharedCheck_1381_;
goto v_resetjp_1375_;
}
else
{
lean_inc(v_a_1374_);
lean_dec(v___x_1366_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1381_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
lean_object* v___x_1379_; 
if (v_isShared_1377_ == 0)
{
v___x_1379_ = v___x_1376_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v_a_1374_);
v___x_1379_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
return v___x_1379_;
}
}
}
}
else
{
lean_object* v___x_1361_; lean_object* v___x_1362_; 
lean_dec_ref_known(v_a_1353_, 2);
lean_dec_ref(v_postNode_1351_);
lean_dec_ref(v_preNode_1350_);
v___x_1361_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3);
v___x_1362_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(v___x_1361_, v___y_1354_, v___y_1355_);
return v___x_1362_;
}
}
case 2:
{
lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1389_; 
lean_dec(v_a_1352_);
lean_dec_ref(v_postNode_1351_);
lean_dec_ref(v_preNode_1350_);
v_isSharedCheck_1389_ = !lean_is_exclusive(v_a_1353_);
if (v_isSharedCheck_1389_ == 0)
{
lean_object* v_unused_1390_; 
v_unused_1390_ = lean_ctor_get(v_a_1353_, 0);
lean_dec(v_unused_1390_);
v___x_1383_ = v_a_1353_;
v_isShared_1384_ = v_isSharedCheck_1389_;
goto v_resetjp_1382_;
}
else
{
lean_dec(v_a_1353_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1389_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1385_; lean_object* v___x_1387_; 
v___x_1385_ = lean_box(0);
if (v_isShared_1384_ == 0)
{
lean_ctor_set_tag(v___x_1383_, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1385_);
v___x_1387_ = v___x_1383_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1385_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(lean_object* v_preNode_1391_, lean_object* v_postNode_1392_, lean_object* v___x_1393_, lean_object* v_as_1394_, size_t v_i_1395_, size_t v_stop_1396_, lean_object* v_b_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
uint8_t v___x_1401_; 
v___x_1401_ = lean_usize_dec_eq(v_i_1395_, v_stop_1396_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = lean_array_uget_borrowed(v_as_1394_, v_i_1395_);
lean_inc(v___x_1402_);
lean_inc(v___x_1393_);
lean_inc_ref(v_postNode_1392_);
lean_inc_ref(v_preNode_1391_);
v___x_1403_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(v_preNode_1391_, v_postNode_1392_, v___x_1393_, v___x_1402_, v___y_1398_, v___y_1399_);
if (lean_ptr_tag(v___x_1403_) == 0)
{
lean_object* v_a_1404_; size_t v___x_1405_; size_t v___x_1406_; 
v_a_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_a_1404_);
lean_dec_ref_known(v___x_1403_, 1);
v___x_1405_ = ((size_t)1ULL);
v___x_1406_ = lean_usize_add(v_i_1395_, v___x_1405_);
v_i_1395_ = v___x_1406_;
v_b_1397_ = v_a_1404_;
goto _start;
}
else
{
lean_dec(v___x_1393_);
lean_dec_ref(v_postNode_1392_);
lean_dec_ref(v_preNode_1391_);
return v___x_1403_;
}
}
else
{
lean_object* v___x_1408_; 
lean_dec(v___x_1393_);
lean_dec_ref(v_postNode_1392_);
lean_dec_ref(v_preNode_1391_);
v___x_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1408_, 0, v_b_1397_);
return v___x_1408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17___boxed(lean_object* v_preNode_1409_, lean_object* v_postNode_1410_, lean_object* v___x_1411_, lean_object* v_as_1412_, lean_object* v_i_1413_, lean_object* v_stop_1414_, lean_object* v_b_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
size_t v_i_boxed_1419_; size_t v_stop_boxed_1420_; lean_object* v_res_1421_; 
v_i_boxed_1419_ = lean_unbox_usize(v_i_1413_);
lean_dec(v_i_1413_);
v_stop_boxed_1420_ = lean_unbox_usize(v_stop_1414_);
lean_dec(v_stop_1414_);
v_res_1421_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1409_, v_postNode_1410_, v___x_1411_, v_as_1412_, v_i_boxed_1419_, v_stop_boxed_1420_, v_b_1415_, v___y_1416_, v___y_1417_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec_ref(v_as_1412_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26___boxed(lean_object* v_preNode_1422_, lean_object* v_postNode_1423_, lean_object* v___x_1424_, lean_object* v_as_1425_, lean_object* v_i_1426_, lean_object* v_stop_1427_, lean_object* v_b_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
size_t v_i_boxed_1432_; size_t v_stop_boxed_1433_; lean_object* v_res_1434_; 
v_i_boxed_1432_ = lean_unbox_usize(v_i_1426_);
lean_dec(v_i_1426_);
v_stop_boxed_1433_ = lean_unbox_usize(v_stop_1427_);
lean_dec(v_stop_1427_);
v_res_1434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(v_preNode_1422_, v_postNode_1423_, v___x_1424_, v_as_1425_, v_i_boxed_1432_, v_stop_boxed_1433_, v_b_1428_, v___y_1429_, v___y_1430_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_dec_ref(v_as_1425_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18___boxed(lean_object* v_preNode_1435_, lean_object* v_postNode_1436_, lean_object* v___x_1437_, lean_object* v_t_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(v_preNode_1435_, v_postNode_1436_, v___x_1437_, v_t_1438_, v___y_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25___boxed(lean_object* v_preNode_1443_, lean_object* v_postNode_1444_, lean_object* v___x_1445_, lean_object* v_x_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(v_preNode_1443_, v_postNode_1444_, v___x_1445_, v_x_1446_, v___y_1447_, v___y_1448_);
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___boxed(lean_object* v_preNode_1451_, lean_object* v_postNode_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(v_preNode_1451_, v_postNode_1452_, v_a_1453_, v_a_1454_, v___y_1455_, v___y_1456_);
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12___boxed(lean_object* v_preNode_1459_, lean_object* v_postNode_1460_, lean_object* v___x_1461_, lean_object* v_t_1462_, lean_object* v_start_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(v_preNode_1459_, v_postNode_1460_, v___x_1461_, v_t_1462_, v_start_1463_, v___y_1464_, v___y_1465_);
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v_start_1463_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___boxed(lean_object* v_preNode_1468_, lean_object* v_postNode_1469_, lean_object* v___x_1470_, lean_object* v_x_1471_, lean_object* v_x_1472_, lean_object* v_x_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
size_t v_x_12864__boxed_1477_; size_t v_x_12865__boxed_1478_; lean_object* v_res_1479_; 
v_x_12864__boxed_1477_ = lean_unbox_usize(v_x_1472_);
lean_dec(v_x_1472_);
v_x_12865__boxed_1478_ = lean_unbox_usize(v_x_1473_);
lean_dec(v_x_1473_);
v_res_1479_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(v_preNode_1468_, v_postNode_1469_, v___x_1470_, v_x_1471_, v_x_12864__boxed_1477_, v_x_12865__boxed_1478_, v___y_1474_, v___y_1475_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(uint8_t v___x_1480_, lean_object* v_val_1481_, lean_object* v_as_1482_, size_t v_sz_1483_, size_t v_i_1484_, lean_object* v_b_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
uint8_t v___x_1489_; 
v___x_1489_ = lean_usize_dec_lt(v_i_1484_, v_sz_1483_);
if (v___x_1489_ == 0)
{
lean_object* v___x_1490_; 
lean_dec(v_val_1481_);
v___x_1490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1490_, 0, v_b_1485_);
return v___x_1490_;
}
else
{
lean_object* v___x_1491_; lean_object* v___f_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___f_1495_; lean_object* v___x_1496_; lean_object* v_a_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1491_ = lean_box(v___x_1480_);
v___f_1492_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1492_, 0, v___x_1491_);
v___x_1493_ = l_Lean_Elab_Tactic_instImpl_00___x40_Lean_Elab_Tactic_Simp_2597418670____hygCtx___hyg_9_;
v___x_1494_ = lean_box(v___x_1480_);
lean_inc(v_val_1481_);
v___f_1495_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___boxed), 9, 3);
lean_closure_set(v___f_1495_, 0, v___x_1493_);
lean_closure_set(v___f_1495_, 1, v_val_1481_);
lean_closure_set(v___f_1495_, 2, v___x_1494_);
v___x_1496_ = lean_box(0);
v_a_1497_ = lean_array_uget_borrowed(v_as_1482_, v_i_1484_);
v___x_1498_ = lean_box(0);
lean_inc(v_a_1497_);
v___x_1499_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(v___f_1492_, v___f_1495_, v___x_1498_, v_a_1497_, v___y_1486_, v___y_1487_);
if (lean_ptr_tag(v___x_1499_) == 0)
{
size_t v___x_1500_; size_t v___x_1501_; 
lean_dec_ref_known(v___x_1499_, 1);
v___x_1500_ = ((size_t)1ULL);
v___x_1501_ = lean_usize_add(v_i_1484_, v___x_1500_);
v_i_1484_ = v___x_1501_;
v_b_1485_ = v___x_1496_;
goto _start;
}
else
{
lean_dec(v_val_1481_);
return v___x_1499_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___boxed(lean_object* v___x_1503_, lean_object* v_val_1504_, lean_object* v_as_1505_, lean_object* v_sz_1506_, lean_object* v_i_1507_, lean_object* v_b_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
uint8_t v___x_13195__boxed_1512_; size_t v_sz_boxed_1513_; size_t v_i_boxed_1514_; lean_object* v_res_1515_; 
v___x_13195__boxed_1512_ = lean_unbox(v___x_1503_);
v_sz_boxed_1513_ = lean_unbox_usize(v_sz_1506_);
lean_dec(v_sz_1506_);
v_i_boxed_1514_ = lean_unbox_usize(v_i_1507_);
lean_dec(v_i_1507_);
v_res_1515_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(v___x_13195__boxed_1512_, v_val_1504_, v_as_1505_, v_sz_boxed_1513_, v_i_boxed_1514_, v_b_1508_, v___y_1509_, v___y_1510_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
lean_dec_ref(v_as_1505_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(lean_object* v_as_1516_, size_t v_lo_1517_, size_t v_hi_1518_, size_t v_i_1519_, size_t v_k_1520_){
_start:
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_usize_dec_lt(v_k_1520_, v_hi_1518_);
if (v___x_1521_ == 0)
{
uint8_t v___x_1522_; 
v___x_1522_ = lean_usize_dec_eq(v_lo_1517_, v_hi_1518_);
if (v___x_1522_ == 0)
{
lean_object* v_as_1523_; uint8_t v___x_1524_; 
v_as_1523_ = lean_array_uswap(v_as_1516_, v_i_1519_, v_hi_1518_);
v___x_1524_ = lean_usize_dec_le(v_hi_1518_, v_i_1519_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; size_t v___x_1526_; size_t v___x_1527_; 
v___x_1525_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v_as_1523_, v_lo_1517_, v_i_1519_, v_lo_1517_, v_lo_1517_);
v___x_1526_ = ((size_t)1ULL);
v___x_1527_ = lean_usize_add(v_i_1519_, v___x_1526_);
v_as_1516_ = v___x_1525_;
v_lo_1517_ = v___x_1527_;
v_i_1519_ = v___x_1527_;
v_k_1520_ = v___x_1527_;
goto _start;
}
else
{
return v_as_1523_;
}
}
else
{
return v_as_1516_;
}
}
else
{
lean_object* v___y_1530_; uint8_t v___x_1542_; 
v___x_1542_ = lean_usize_dec_eq(v_k_1520_, v_lo_1517_);
if (v___x_1542_ == 0)
{
v___y_1530_ = v_as_1516_;
goto v___jp_1529_;
}
else
{
size_t v___x_1543_; size_t v___x_1544_; size_t v___x_1545_; size_t v_mid_1546_; lean_object* v___y_1548_; lean_object* v___y_1554_; lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1543_ = lean_usize_sub(v_hi_1518_, v_lo_1517_);
v___x_1544_ = ((size_t)1ULL);
v___x_1545_ = lean_usize_shift_right(v___x_1543_, v___x_1544_);
v_mid_1546_ = lean_usize_add(v_lo_1517_, v___x_1545_);
v___x_1559_ = lean_array_uget_borrowed(v_as_1516_, v_mid_1546_);
v___x_1560_ = lean_array_uget_borrowed(v_as_1516_, v_lo_1517_);
v___x_1561_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1559_, v___x_1560_);
if (v___x_1561_ == 0)
{
v___y_1554_ = v_as_1516_;
goto v___jp_1553_;
}
else
{
lean_object* v___x_1562_; 
v___x_1562_ = lean_array_uswap(v_as_1516_, v_lo_1517_, v_mid_1546_);
v___y_1554_ = v___x_1562_;
goto v___jp_1553_;
}
v___jp_1547_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1549_ = lean_array_uget_borrowed(v___y_1548_, v_mid_1546_);
v___x_1550_ = lean_array_uget_borrowed(v___y_1548_, v_hi_1518_);
v___x_1551_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1549_, v___x_1550_);
if (v___x_1551_ == 0)
{
v___y_1530_ = v___y_1548_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1552_; 
v___x_1552_ = lean_array_uswap(v___y_1548_, v_mid_1546_, v_hi_1518_);
v___y_1530_ = v___x_1552_;
goto v___jp_1529_;
}
}
v___jp_1553_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; uint8_t v___x_1557_; 
v___x_1555_ = lean_array_uget_borrowed(v___y_1554_, v_hi_1518_);
v___x_1556_ = lean_array_uget_borrowed(v___y_1554_, v_lo_1517_);
v___x_1557_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1555_, v___x_1556_);
if (v___x_1557_ == 0)
{
v___y_1548_ = v___y_1554_;
goto v___jp_1547_;
}
else
{
lean_object* v___x_1558_; 
v___x_1558_ = lean_array_uswap(v___y_1554_, v_lo_1517_, v_hi_1518_);
v___y_1548_ = v___x_1558_;
goto v___jp_1547_;
}
}
}
v___jp_1529_:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; uint8_t v___x_1533_; 
v___x_1531_ = lean_array_uget_borrowed(v___y_1530_, v_k_1520_);
v___x_1532_ = lean_array_uget_borrowed(v___y_1530_, v_hi_1518_);
v___x_1533_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1531_, v___x_1532_);
if (v___x_1533_ == 0)
{
size_t v___x_1534_; size_t v___x_1535_; 
v___x_1534_ = ((size_t)1ULL);
v___x_1535_ = lean_usize_add(v_k_1520_, v___x_1534_);
v_as_1516_ = v___y_1530_;
v_k_1520_ = v___x_1535_;
goto _start;
}
else
{
lean_object* v___x_1537_; size_t v___x_1538_; size_t v___x_1539_; size_t v___x_1540_; 
v___x_1537_ = lean_array_uswap(v___y_1530_, v_i_1519_, v_k_1520_);
v___x_1538_ = ((size_t)1ULL);
v___x_1539_ = lean_usize_add(v_i_1519_, v___x_1538_);
v___x_1540_ = lean_usize_add(v_k_1520_, v___x_1538_);
v_as_1516_ = v___x_1537_;
v_i_1519_ = v___x_1539_;
v_k_1520_ = v___x_1540_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg___boxed(lean_object* v_as_1563_, lean_object* v_lo_1564_, lean_object* v_hi_1565_, lean_object* v_i_1566_, lean_object* v_k_1567_){
_start:
{
size_t v_lo_boxed_1568_; size_t v_hi_boxed_1569_; size_t v_i_boxed_1570_; size_t v_k_boxed_1571_; lean_object* v_res_1572_; 
v_lo_boxed_1568_ = lean_unbox_usize(v_lo_1564_);
lean_dec(v_lo_1564_);
v_hi_boxed_1569_ = lean_unbox_usize(v_hi_1565_);
lean_dec(v_hi_1565_);
v_i_boxed_1570_ = lean_unbox_usize(v_i_1566_);
lean_dec(v_i_1566_);
v_k_boxed_1571_ = lean_unbox_usize(v_k_1567_);
lean_dec(v_k_1567_);
v_res_1572_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v_as_1563_, v_lo_boxed_1568_, v_hi_boxed_1569_, v_i_boxed_1570_, v_k_boxed_1571_);
return v_res_1572_;
}
}
static lean_object* _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1573_ = lean_box(0);
v___x_1574_ = lean_unsigned_to_nat(16u);
v___x_1575_ = lean_mk_array(v___x_1574_, v___x_1573_);
return v___x_1575_;
}
}
static lean_object* _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1576_ = lean_obj_once(&l_Lean_Linter_unusedSimpArgs___lam__1___closed__0, &l_Lean_Linter_unusedSimpArgs___lam__1___closed__0_once, _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__0);
v___x_1577_ = lean_unsigned_to_nat(0u);
v___x_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1577_);
lean_ctor_set(v___x_1578_, 1, v___x_1576_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__1(lean_object* v___f_1579_, lean_object* v_cmdStx_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v___x_1584_; lean_object* v_a_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1657_; 
v___x_1584_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(v___y_1581_, v___y_1582_);
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1584_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1587_ = v___x_1584_;
v_isShared_1588_ = v_isSharedCheck_1657_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_a_1585_);
lean_dec(v___x_1584_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1657_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1589_ = l_Lean_Elab_Tactic_linter_unusedSimpArgs;
v___x_1590_ = l_Lean_Linter_getLinterValue(v___x_1589_, v_a_1585_);
lean_dec(v_a_1585_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; lean_object* v___x_1593_; 
lean_dec_ref(v___f_1579_);
v___x_1591_ = lean_box(0);
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 0, v___x_1591_);
v___x_1593_ = v___x_1587_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
return v___x_1593_;
}
}
else
{
uint8_t v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = 0;
v___x_1596_ = l_Lean_Syntax_getRange_x3f(v_cmdStx_1580_, v___x_1595_);
if (lean_obj_tag(v___x_1596_) == 1)
{
lean_object* v___x_1597_; lean_object* v_infoState_1598_; lean_object* v_trees_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; size_t v_sz_1605_; size_t v___x_1606_; lean_object* v___x_1607_; 
lean_dec_ref_known(v___x_1596_, 1);
lean_del_object(v___x_1587_);
v___x_1597_ = lean_st_ref_get(v___y_1582_);
v_infoState_1598_ = lean_ctor_get(v___x_1597_, 8);
lean_inc_ref(v_infoState_1598_);
lean_dec(v___x_1597_);
v_trees_1599_ = lean_ctor_get(v_infoState_1598_, 2);
lean_inc_ref(v_trees_1599_);
lean_dec_ref(v_infoState_1598_);
v___x_1600_ = l_Lean_PersistentArray_toArray___redArg(v_trees_1599_);
lean_dec_ref(v_trees_1599_);
v___x_1601_ = lean_unsigned_to_nat(0u);
v___x_1602_ = lean_obj_once(&l_Lean_Linter_unusedSimpArgs___lam__1___closed__1, &l_Lean_Linter_unusedSimpArgs___lam__1___closed__1_once, _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__1);
v___x_1603_ = lean_st_mk_ref(v___x_1602_);
v___x_1604_ = lean_box(0);
v_sz_1605_ = lean_array_size(v___x_1600_);
v___x_1606_ = ((size_t)0ULL);
lean_inc(v___x_1603_);
v___x_1607_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(v___x_1590_, v___x_1603_, v___x_1600_, v_sz_1605_, v___x_1606_, v___x_1604_, v___y_1581_, v___y_1582_);
lean_dec_ref(v___x_1600_);
if (lean_ptr_tag(v___x_1607_) == 0)
{
lean_object* v___x_1608_; lean_object* v___y_1610_; lean_object* v___y_1622_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v___y_1625_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1640_; lean_object* v_size_1646_; lean_object* v_buckets_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
lean_dec_ref_known(v___x_1607_, 1);
v___x_1608_ = lean_st_ref_get(v___x_1603_);
lean_dec(v___x_1603_);
v_size_1646_ = lean_ctor_get(v___x_1608_, 0);
lean_inc(v_size_1646_);
v_buckets_1647_ = lean_ctor_get(v___x_1608_, 1);
lean_inc_ref(v_buckets_1647_);
lean_dec(v___x_1608_);
v___x_1648_ = lean_mk_empty_array_with_capacity(v_size_1646_);
lean_dec(v_size_1646_);
v___x_1649_ = lean_array_get_size(v_buckets_1647_);
v___x_1650_ = lean_nat_dec_lt(v___x_1601_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_dec_ref(v_buckets_1647_);
v___y_1640_ = v___x_1648_;
goto v___jp_1639_;
}
else
{
size_t v___x_1651_; lean_object* v___x_1652_; 
v___x_1651_ = lean_usize_of_nat(v___x_1649_);
v___x_1652_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(v_buckets_1647_, v___x_1606_, v___x_1651_, v___x_1648_);
lean_dec_ref(v_buckets_1647_);
v___y_1640_ = v___x_1652_;
goto v___jp_1639_;
}
v___jp_1609_:
{
size_t v_sz_1611_; lean_object* v___x_1612_; 
v_sz_1611_ = lean_array_size(v___y_1610_);
v___x_1612_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(v___y_1610_, v_sz_1611_, v___x_1606_, v___x_1604_, v___y_1581_, v___y_1582_);
lean_dec_ref(v___y_1610_);
if (lean_ptr_tag(v___x_1612_) == 0)
{
lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1619_; 
v_isSharedCheck_1619_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; 
v_unused_1620_ = lean_ctor_get(v___x_1612_, 0);
lean_dec(v_unused_1620_);
v___x_1614_ = v___x_1612_;
v_isShared_1615_ = v_isSharedCheck_1619_;
goto v_resetjp_1613_;
}
else
{
lean_dec(v___x_1612_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1619_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1617_; 
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 0, v___x_1604_);
v___x_1617_ = v___x_1614_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1604_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
}
else
{
return v___x_1612_;
}
}
v___jp_1621_:
{
size_t v___x_1626_; lean_object* v___x_1627_; uint8_t v___x_1628_; 
v___x_1626_ = lean_usize_of_nat(v___y_1622_);
v___x_1627_ = lean_usize_to_nat(v___x_1626_);
v___x_1628_ = lean_nat_dec_eq(v___x_1627_, v___y_1622_);
lean_dec(v___x_1627_);
if (v___x_1628_ == 0)
{
lean_object* v___x_1629_; 
v___x_1629_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1579_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1625_);
lean_dec(v___y_1622_);
v___y_1610_ = v___x_1629_;
goto v___jp_1609_;
}
else
{
size_t v_lo_1630_; size_t v_hi_1631_; lean_object* v___x_1632_; 
lean_dec(v___y_1622_);
lean_dec_ref(v___f_1579_);
v_lo_1630_ = lean_usize_of_nat(v___y_1624_);
lean_dec(v___y_1624_);
v_hi_1631_ = lean_usize_of_nat(v___y_1625_);
lean_dec(v___y_1625_);
v___x_1632_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v___y_1623_, v_lo_1630_, v_hi_1631_, v_lo_1630_, v_lo_1630_);
v___y_1610_ = v___x_1632_;
goto v___jp_1609_;
}
}
v___jp_1633_:
{
uint8_t v___x_1638_; 
v___x_1638_ = lean_nat_dec_le(v___y_1637_, v___y_1634_);
if (v___x_1638_ == 0)
{
lean_dec(v___y_1634_);
lean_inc(v___y_1637_);
v___y_1622_ = v___y_1635_;
v___y_1623_ = v___y_1636_;
v___y_1624_ = v___y_1637_;
v___y_1625_ = v___y_1637_;
goto v___jp_1621_;
}
else
{
v___y_1622_ = v___y_1635_;
v___y_1623_ = v___y_1636_;
v___y_1624_ = v___y_1637_;
v___y_1625_ = v___y_1634_;
goto v___jp_1621_;
}
}
v___jp_1639_:
{
lean_object* v___x_1641_; uint8_t v___x_1642_; 
v___x_1641_ = lean_array_get_size(v___y_1640_);
v___x_1642_ = lean_nat_dec_eq(v___x_1641_, v___x_1601_);
if (v___x_1642_ == 0)
{
lean_object* v___x_1643_; lean_object* v___x_1644_; uint8_t v___x_1645_; 
v___x_1643_ = lean_unsigned_to_nat(1u);
v___x_1644_ = lean_nat_sub(v___x_1641_, v___x_1643_);
v___x_1645_ = lean_nat_dec_le(v___x_1601_, v___x_1644_);
if (v___x_1645_ == 0)
{
lean_inc(v___x_1644_);
v___y_1634_ = v___x_1644_;
v___y_1635_ = v___x_1641_;
v___y_1636_ = v___y_1640_;
v___y_1637_ = v___x_1644_;
goto v___jp_1633_;
}
else
{
v___y_1634_ = v___x_1644_;
v___y_1635_ = v___x_1641_;
v___y_1636_ = v___y_1640_;
v___y_1637_ = v___x_1601_;
goto v___jp_1633_;
}
}
else
{
lean_dec_ref(v___f_1579_);
v___y_1610_ = v___y_1640_;
goto v___jp_1609_;
}
}
}
else
{
lean_dec(v___x_1603_);
lean_dec_ref(v___f_1579_);
return v___x_1607_;
}
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1655_; 
lean_dec(v___x_1596_);
lean_dec_ref(v___f_1579_);
v___x_1653_ = lean_box(0);
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 0, v___x_1653_);
v___x_1655_ = v___x_1587_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___boxed(lean_object* v___f_1658_, lean_object* v_cmdStx_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_Lean_Linter_unusedSimpArgs___lam__1(v___f_1658_, v_cmdStx_1659_, v___y_1660_, v___y_1661_);
lean_dec(v___y_1661_);
lean_dec_ref(v___y_1660_);
lean_dec(v_cmdStx_1659_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0(lean_object* v_o_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
lean_object* v___x_1681_; 
v___x_1681_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(v_o_1677_, v___y_1679_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___boxed(lean_object* v_o_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v_res_1686_; 
v_res_1686_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0(v_o_1682_, v___y_1683_, v___y_1684_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1(lean_object* v_00_u03b2_1687_, lean_object* v_m_1688_, lean_object* v_a_1689_, lean_object* v_b_1690_){
_start:
{
lean_object* v___x_1691_; 
v___x_1691_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(v_m_1688_, v_a_1689_, v_b_1690_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2(lean_object* v_00_u03b2_1692_, lean_object* v_m_1693_, lean_object* v_a_1694_){
_start:
{
lean_object* v___x_1695_; 
v___x_1695_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(v_m_1693_, v_a_1694_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___boxed(lean_object* v_00_u03b2_1696_, lean_object* v_m_1697_, lean_object* v_a_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2(v_00_u03b2_1696_, v_m_1697_, v_a_1698_);
lean_dec_ref(v_a_1698_);
lean_dec_ref(v_m_1697_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4(lean_object* v_00_u03b1_1700_, lean_object* v_ref_1701_, lean_object* v_msg_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v___x_1706_; 
v___x_1706_ = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(v_ref_1701_, v_msg_1702_, v___y_1703_, v___y_1704_);
return v___x_1706_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___boxed(lean_object* v_00_u03b1_1707_, lean_object* v_ref_1708_, lean_object* v_msg_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v_res_1713_; 
v_res_1713_ = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4(v_00_u03b1_1707_, v_ref_1708_, v_msg_1709_, v___y_1710_, v___y_1711_);
lean_dec(v___y_1711_);
lean_dec_ref(v___y_1710_);
lean_dec(v_ref_1708_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6(lean_object* v_upperBound_1714_, lean_object* v_snd_1715_, lean_object* v_fst_1716_, lean_object* v_inst_1717_, lean_object* v_R_1718_, lean_object* v_a_1719_, lean_object* v_b_1720_, lean_object* v_c_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(v_upperBound_1714_, v_snd_1715_, v_fst_1716_, v_a_1719_, v_b_1720_, v___y_1722_, v___y_1723_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___boxed(lean_object* v_upperBound_1726_, lean_object* v_snd_1727_, lean_object* v_fst_1728_, lean_object* v_inst_1729_, lean_object* v_R_1730_, lean_object* v_a_1731_, lean_object* v_b_1732_, lean_object* v_c_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v_res_1737_; 
v_res_1737_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6(v_upperBound_1726_, v_snd_1727_, v_fst_1728_, v_inst_1729_, v_R_1730_, v_a_1731_, v_b_1732_, v_c_1733_, v___y_1734_, v___y_1735_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v_snd_1727_);
lean_dec(v_upperBound_1726_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9(lean_object* v_n_1738_, lean_object* v_as_1739_, size_t v_lo_1740_, size_t v_hi_1741_, size_t v_i_1742_, size_t v_k_1743_, lean_object* v_hli_1744_, lean_object* v_hik_1745_, lean_object* v_hkh_1746_, lean_object* v_hhn_1747_){
_start:
{
lean_object* v___x_1748_; 
v___x_1748_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v_as_1739_, v_lo_1740_, v_hi_1741_, v_i_1742_, v_k_1743_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___boxed(lean_object* v_n_1749_, lean_object* v_as_1750_, lean_object* v_lo_1751_, lean_object* v_hi_1752_, lean_object* v_i_1753_, lean_object* v_k_1754_, lean_object* v_hli_1755_, lean_object* v_hik_1756_, lean_object* v_hkh_1757_, lean_object* v_hhn_1758_){
_start:
{
size_t v_lo_boxed_1759_; size_t v_hi_boxed_1760_; size_t v_i_boxed_1761_; size_t v_k_boxed_1762_; lean_object* v_res_1763_; 
v_lo_boxed_1759_ = lean_unbox_usize(v_lo_1751_);
lean_dec(v_lo_1751_);
v_hi_boxed_1760_ = lean_unbox_usize(v_hi_1752_);
lean_dec(v_hi_1752_);
v_i_boxed_1761_ = lean_unbox_usize(v_i_1753_);
lean_dec(v_i_1753_);
v_k_boxed_1762_ = lean_unbox_usize(v_k_1754_);
lean_dec(v_k_1754_);
v_res_1763_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9(v_n_1749_, v_as_1750_, v_lo_boxed_1759_, v_hi_boxed_1760_, v_i_boxed_1761_, v_k_boxed_1762_, v_hli_1755_, v_hik_1756_, v_hkh_1757_, v_hhn_1758_);
lean_dec(v_n_1749_);
return v_res_1763_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2(lean_object* v_00_u03b2_1764_, lean_object* v_a_1765_, lean_object* v_x_1766_){
_start:
{
uint8_t v___x_1767_; 
v___x_1767_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(v_a_1765_, v_x_1766_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1768_, lean_object* v_a_1769_, lean_object* v_x_1770_){
_start:
{
uint8_t v_res_1771_; lean_object* v_r_1772_; 
v_res_1771_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2(v_00_u03b2_1768_, v_a_1769_, v_x_1770_);
lean_dec(v_x_1770_);
lean_dec_ref(v_a_1769_);
v_r_1772_ = lean_box(v_res_1771_);
return v_r_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3(lean_object* v_00_u03b2_1773_, lean_object* v_data_1774_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(v_data_1774_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4(lean_object* v_00_u03b2_1776_, lean_object* v_a_1777_, lean_object* v_b_1778_, lean_object* v_x_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(v_a_1777_, v_b_1778_, v_x_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6(lean_object* v_00_u03b2_1781_, lean_object* v_a_1782_, lean_object* v_x_1783_){
_start:
{
lean_object* v___x_1784_; 
v___x_1784_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(v_a_1782_, v_x_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___boxed(lean_object* v_00_u03b2_1785_, lean_object* v_a_1786_, lean_object* v_x_1787_){
_start:
{
lean_object* v_res_1788_; 
v_res_1788_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6(v_00_u03b2_1785_, v_a_1786_, v_x_1787_);
lean_dec(v_x_1787_);
lean_dec_ref(v_a_1786_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11(lean_object* v_msgData_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
lean_object* v___x_1793_; 
v___x_1793_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(v_msgData_1789_, v___y_1791_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___boxed(lean_object* v_msgData_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11(v_msgData_1794_, v___y_1795_, v___y_1796_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9(lean_object* v_00_u03b1_1799_, lean_object* v_msg_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(v_msg_1800_, v___y_1801_, v___y_1802_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___boxed(lean_object* v_00_u03b1_1805_, lean_object* v_msg_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9(v_00_u03b1_1805_, v_msg_1806_, v___y_1807_, v___y_1808_);
lean_dec(v___y_1808_);
lean_dec_ref(v___y_1807_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1811_, lean_object* v_i_1812_, lean_object* v_source_1813_, lean_object* v_target_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(v_i_1812_, v_source_1813_, v_target_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12(lean_object* v_msgData_1816_, lean_object* v_macroStack_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_){
_start:
{
lean_object* v___x_1821_; 
v___x_1821_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(v_msgData_1816_, v_macroStack_1817_, v___y_1819_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___boxed(lean_object* v_msgData_1822_, lean_object* v_macroStack_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_){
_start:
{
lean_object* v_res_1827_; 
v_res_1827_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12(v_msgData_1822_, v_macroStack_1823_, v___y_1824_, v___y_1825_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16(lean_object* v_00_u03b2_1828_, lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(v_x_1829_, v_x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1833_; lean_object* v___x_1834_; 
v___x_1833_ = ((lean_object*)(l_Lean_Linter_unusedSimpArgs));
v___x_1834_ = l_Lean_Elab_Command_addLinter(v___x_1833_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2____boxed(lean_object* v_a_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_();
return v_res_1836_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_UnusedSimpArgs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_UnusedSimpArgs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Lean_Linter_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_UnusedSimpArgs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_UnusedSimpArgs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_UnusedSimpArgs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_UnusedSimpArgs(builtin);
}
#ifdef __cplusplus
}
#endif
