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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftCoreM___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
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
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_unusedSimpArgs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Linter_unusedSimpArgs___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___closed__0;
static lean_once_cell_t l_Lean_Linter_unusedSimpArgs___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_unusedSimpArgs___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(lean_object* v_upperBound_1_, lean_object* v_i_2_, lean_object* v_simpArgs_3_, lean_object* v_a_4_, lean_object* v_b_5_){
_start:
{
lean_object* v_a_8_; uint8_t v___x_13_; 
v___x_13_ = lean_nat_dec_lt(v_a_4_, v_upperBound_1_);
if (v___x_13_ == 0)
{
uint8_t v_tag_14_; 
lean_dec(v_a_4_);
v_tag_14_ = 0;
struct lean_results_1 _res = {v_b_5_, v_tag_14_};
return _res;
}
else
{
uint8_t v___x_15_; 
v___x_15_ = lean_nat_dec_eq(v_a_4_, v_i_2_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_array_fget_borrowed(v_simpArgs_3_, v_a_4_);
lean_inc(v___x_16_);
v___x_17_ = lean_array_push(v_b_5_, v___x_16_);
v_a_8_ = v___x_17_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg___boxed(lean_object* v_upperBound_18_, lean_object* v_i_19_, lean_object* v_simpArgs_20_, lean_object* v_a_21_, lean_object* v_b_22_, lean_object* v___y_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(v_upperBound_18_, v_i_19_, v_simpArgs_20_, v_a_21_, v_b_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec_ref(v_simpArgs_20_);
lean_dec(v_i_19_);
lean_dec(v_upperBound_18_);
return v_res_24_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_25_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_26_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__0);
v___x_27_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_28_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1);
v___x_29_ = lean_unsigned_to_nat(0u);
v___x_30_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
lean_ctor_set(v___x_30_, 1, v___x_29_);
lean_ctor_set(v___x_30_, 2, v___x_29_);
lean_ctor_set(v___x_30_, 3, v___x_29_);
lean_ctor_set(v___x_30_, 4, v___x_28_);
lean_ctor_set(v___x_30_, 5, v___x_28_);
lean_ctor_set(v___x_30_, 6, v___x_28_);
lean_ctor_set(v___x_30_, 7, v___x_28_);
lean_ctor_set(v___x_30_, 8, v___x_28_);
lean_ctor_set(v___x_30_, 9, v___x_28_);
lean_ctor_set(v___x_30_, 10, v___x_28_);
return v___x_30_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_unsigned_to_nat(32u);
v___x_32_ = lean_mk_empty_array_with_capacity(v___x_31_);
v___x_33_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4(void){
_start:
{
size_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_34_ = ((size_t)5ULL);
v___x_35_ = lean_unsigned_to_nat(0u);
v___x_36_ = lean_unsigned_to_nat(32u);
v___x_37_ = lean_mk_empty_array_with_capacity(v___x_36_);
v___x_38_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__3);
v___x_39_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_ctor_set(v___x_39_, 1, v___x_37_);
lean_ctor_set(v___x_39_, 2, v___x_35_);
lean_ctor_set(v___x_39_, 3, v___x_35_);
lean_ctor_set_usize(v___x_39_, 4, v___x_34_);
return v___x_39_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5(void){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_40_ = lean_box(1);
v___x_41_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__4);
v___x_42_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__1);
v___x_43_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
lean_ctor_set(v___x_43_, 1, v___x_41_);
lean_ctor_set(v___x_43_, 2, v___x_40_);
return v___x_43_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(lean_object* v_msgData_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v___x_48_; lean_object* v_toCold_49_; lean_object* v_env_50_; lean_object* v_options_51_; uint8_t v___x_52_; lean_object* v_env_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; uint8_t v_tag_58_; 
v___x_48_ = lean_st_ref_get(v___y_46_);
v_toCold_49_ = lean_ctor_get(v___y_45_, 0);
v_env_50_ = lean_ctor_get(v___x_48_, 0);
lean_inc_ref(v_env_50_);
lean_dec(v___x_48_);
v_options_51_ = lean_ctor_get(v_toCold_49_, 2);
v___x_52_ = 0;
v_env_53_ = l_Lean_Environment_setRecordingDeps(v_env_50_, v___x_52_);
v___x_54_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2);
v___x_55_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5);
lean_inc_ref(v_options_51_);
v___x_56_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_56_, 0, v_env_53_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
lean_ctor_set(v___x_56_, 2, v___x_55_);
lean_ctor_set(v___x_56_, 3, v_options_51_);
v___x_57_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_56_);
lean_ctor_set(v___x_57_, 1, v_msgData_44_);
v_tag_58_ = 0;
struct lean_results_1 _res = {v___x_57_, v_tag_58_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___boxed(lean_object* v_msgData_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(v_msgData_59_, v___y_60_, v___y_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(lean_object* v_msg_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_ref_68_; lean_object* v___y_69_; uint8_t v___y_70_; lean_object* v___x_71_; uint8_t v_tag_72_; 
v_ref_68_ = lean_ctor_get(v___y_65_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(v_msg_64_, v___y_65_, v___y_66_);
v___y_69_ = _res.v0;
v___y_70_ = _res.v1;
}
lean_inc(v_ref_68_);
v___x_71_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_71_, 0, v_ref_68_);
lean_ctor_set(v___x_71_, 1, v___y_69_);
v_tag_72_ = 1;
struct lean_results_1 _res = {v___x_71_, v_tag_72_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg___boxed(lean_object* v_msg_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v_res_77_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(v_msg_73_, v___y_74_, v___y_75_);
v_res_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_77_, 0, _res.v0);
}
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
return v_res_77_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_86_, lean_object* v_x_87_){
_start:
{
if (lean_obj_tag(v_x_87_) == 1)
{
lean_object* v_pre_88_; 
v_pre_88_ = lean_ctor_get(v_x_87_, 0);
switch(lean_obj_tag(v_pre_88_))
{
case 1:
{
lean_object* v_pre_89_; 
v_pre_89_ = lean_ctor_get(v_pre_88_, 0);
switch(lean_obj_tag(v_pre_89_))
{
case 0:
{
lean_object* v_str_90_; lean_object* v_str_91_; lean_object* v___x_92_; uint8_t v___x_93_; 
v_str_90_ = lean_ctor_get(v_x_87_, 1);
v_str_91_ = lean_ctor_get(v_pre_88_, 1);
v___x_92_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_93_ = lean_string_dec_eq(v_str_91_, v___x_92_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; uint8_t v___x_95_; 
v___x_94_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_95_ = lean_string_dec_eq(v_str_91_, v___x_94_);
if (v___x_95_ == 0)
{
return v___x_95_;
}
else
{
lean_object* v___x_96_; uint8_t v___x_97_; 
v___x_96_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_97_ = lean_string_dec_eq(v_str_90_, v___x_96_);
if (v___x_97_ == 0)
{
return v___x_97_;
}
else
{
return v_suppressElabErrors_86_;
}
}
}
else
{
lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_99_ = lean_string_dec_eq(v_str_90_, v___x_98_);
if (v___x_99_ == 0)
{
return v___x_99_;
}
else
{
return v_suppressElabErrors_86_;
}
}
}
case 1:
{
lean_object* v_pre_100_; 
v_pre_100_ = lean_ctor_get(v_pre_89_, 0);
if (lean_obj_tag(v_pre_100_) == 0)
{
lean_object* v_str_101_; lean_object* v_str_102_; lean_object* v_str_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v_str_101_ = lean_ctor_get(v_x_87_, 1);
v_str_102_ = lean_ctor_get(v_pre_88_, 1);
v_str_103_ = lean_ctor_get(v_pre_89_, 1);
v___x_104_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_105_ = lean_string_dec_eq(v_str_103_, v___x_104_);
if (v___x_105_ == 0)
{
return v___x_105_;
}
else
{
lean_object* v___x_106_; uint8_t v___x_107_; 
v___x_106_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_107_ = lean_string_dec_eq(v_str_102_, v___x_106_);
if (v___x_107_ == 0)
{
return v___x_107_;
}
else
{
lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_108_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_109_ = lean_string_dec_eq(v_str_101_, v___x_108_);
if (v___x_109_ == 0)
{
return v___x_109_;
}
else
{
return v_suppressElabErrors_86_;
}
}
}
}
else
{
uint8_t v___x_110_; 
v___x_110_ = 0;
return v___x_110_;
}
}
default: 
{
uint8_t v___x_111_; 
v___x_111_ = 0;
return v___x_111_;
}
}
}
case 0:
{
lean_object* v_str_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v_str_112_ = lean_ctor_get(v_x_87_, 1);
v___x_113_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___closed__7));
v___x_114_ = lean_string_dec_eq(v_str_112_, v___x_113_);
if (v___x_114_ == 0)
{
return v___x_114_;
}
else
{
return v_suppressElabErrors_86_;
}
}
default: 
{
uint8_t v___x_115_; 
v___x_115_ = 0;
return v___x_115_;
}
}
}
else
{
uint8_t v___x_116_; 
v___x_116_ = 0;
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_117_, lean_object* v_x_118_){
_start:
{
uint8_t v_suppressElabErrors_boxed_119_; uint8_t v_res_120_; lean_object* v_r_121_; 
v_suppressElabErrors_boxed_119_ = lean_unbox(v_suppressElabErrors_117_);
v_res_120_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_119_, v_x_118_);
lean_dec(v_x_118_);
v_r_121_ = lean_box(v_res_120_);
return v_r_121_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(lean_object* v_opts_122_, lean_object* v_opt_123_){
_start:
{
lean_object* v_name_124_; lean_object* v_defValue_125_; lean_object* v_map_126_; lean_object* v___x_127_; 
v_name_124_ = lean_ctor_get(v_opt_123_, 0);
v_defValue_125_ = lean_ctor_get(v_opt_123_, 1);
v_map_126_ = lean_ctor_get(v_opts_122_, 0);
v___x_127_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_126_, v_name_124_);
if (!lean_is_scalar(v___x_127_))
{
lean_object* v_val_129_; 
v_val_129_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_val_129_);
lean_dec_ref_known(v___x_127_, 1);
if (lean_obj_tag(v_val_129_) == 1)
{
uint8_t v_v_130_; 
v_v_130_ = lean_ctor_get_uint8(v_val_129_, 0);
lean_dec_ref_known(v_val_129_, 0);
return v_v_130_;
}
else
{
uint8_t v___x_131_; 
lean_dec(v_val_129_);
v___x_131_ = lean_unbox(v_defValue_125_);
return v___x_131_;
}
}
else
{
uint8_t v___x_128_; 
v___x_128_ = lean_unbox(v_defValue_125_);
return v___x_128_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_opts_132_, lean_object* v_opt_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(v_opts_132_, v_opt_133_);
lean_dec_ref(v_opt_133_);
lean_dec_ref(v_opts_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(lean_object* v_ref_137_, lean_object* v_msgData_138_, uint8_t v_severity_139_, uint8_t v_isSilent_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
lean_object* v___y_145_; lean_object* v___y_146_; lean_object* v___y_147_; uint8_t v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; uint8_t v___y_151_; lean_object* v_toCold_152_; lean_object* v___y_153_; lean_object* v___y_182_; lean_object* v___y_183_; lean_object* v___y_184_; lean_object* v___y_185_; uint8_t v___y_186_; uint8_t v___y_187_; uint8_t v___y_188_; lean_object* v___y_189_; lean_object* v___y_203_; lean_object* v___y_204_; uint8_t v___y_205_; lean_object* v___y_206_; uint8_t v___y_207_; uint8_t v___y_208_; lean_object* v___y_209_; uint8_t v___y_213_; uint8_t v___y_214_; uint8_t v___x_224_; uint8_t v___y_226_; uint8_t v___x_232_; 
v___x_224_ = 2;
v___x_232_ = l_Lean_instBEqMessageSeverity_beq(v_severity_139_, v___x_224_);
if (v___x_232_ == 0)
{
v___y_226_ = v___x_232_;
goto v___jp_225_;
}
else
{
uint8_t v___x_233_; 
lean_inc_ref(v_msgData_138_);
v___x_233_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_138_);
if (v___x_233_ == 0)
{
v___y_226_ = v___x_233_;
goto v___jp_225_;
}
else
{
lean_object* v___x_234_; uint8_t v_tag_235_; 
lean_dec_ref(v_msgData_138_);
v___x_234_ = lean_box(0);
v_tag_235_ = 0;
struct lean_results_1 _res = {v___x_234_, v_tag_235_};
return _res;
}
}
v___jp_144_:
{
lean_object* v_currNamespace_154_; lean_object* v_openDecls_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v_env_160_; lean_object* v_nextMacroScope_161_; lean_object* v_ngen_162_; lean_object* v_auxDeclNGen_163_; lean_object* v_traceState_164_; lean_object* v_cache_165_; lean_object* v_recordedDeps_166_; lean_object* v_messages_167_; lean_object* v_infoState_168_; lean_object* v_snapshotTasks_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_180_; 
v_currNamespace_154_ = lean_ctor_get(v_toCold_152_, 4);
v_openDecls_155_ = lean_ctor_get(v_toCold_152_, 5);
lean_inc(v_openDecls_155_);
lean_inc(v_currNamespace_154_);
v___x_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_156_, 0, v_currNamespace_154_);
lean_ctor_set(v___x_156_, 1, v_openDecls_155_);
v___x_157_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v___y_150_);
lean_inc_ref(v___y_145_);
lean_inc_ref(v___y_149_);
v___x_158_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_158_, 0, v___y_149_);
lean_ctor_set(v___x_158_, 1, v___y_146_);
lean_ctor_set(v___x_158_, 2, v___y_147_);
lean_ctor_set(v___x_158_, 3, v___y_145_);
lean_ctor_set(v___x_158_, 4, v___x_157_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5, v___y_148_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5 + 1, v___y_151_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5 + 2, v_isSilent_140_);
v___x_159_ = lean_st_ref_take(v___y_153_);
v_env_160_ = lean_ctor_get(v___x_159_, 0);
v_nextMacroScope_161_ = lean_ctor_get(v___x_159_, 1);
v_ngen_162_ = lean_ctor_get(v___x_159_, 2);
v_auxDeclNGen_163_ = lean_ctor_get(v___x_159_, 3);
v_traceState_164_ = lean_ctor_get(v___x_159_, 4);
v_cache_165_ = lean_ctor_get(v___x_159_, 5);
v_recordedDeps_166_ = lean_ctor_get(v___x_159_, 6);
v_messages_167_ = lean_ctor_get(v___x_159_, 7);
v_infoState_168_ = lean_ctor_get(v___x_159_, 8);
v_snapshotTasks_169_ = lean_ctor_get(v___x_159_, 9);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_159_);
if (v_isSharedCheck_180_ == 0)
{
v___x_171_ = v___x_159_;
v_isShared_172_ = v_isSharedCheck_180_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_snapshotTasks_169_);
lean_inc(v_infoState_168_);
lean_inc(v_messages_167_);
lean_inc(v_recordedDeps_166_);
lean_inc(v_cache_165_);
lean_inc(v_traceState_164_);
lean_inc(v_auxDeclNGen_163_);
lean_inc(v_ngen_162_);
lean_inc(v_nextMacroScope_161_);
lean_inc(v_env_160_);
lean_dec(v___x_159_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_180_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_173_ = lean_box(0);
v___x_174_ = l_Lean_MessageLog_add(v___x_158_, v_messages_167_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 7, v___x_174_);
v___x_176_ = v___x_171_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_env_160_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_nextMacroScope_161_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v_ngen_162_);
lean_ctor_set(v_reuseFailAlloc_179_, 3, v_auxDeclNGen_163_);
lean_ctor_set(v_reuseFailAlloc_179_, 4, v_traceState_164_);
lean_ctor_set(v_reuseFailAlloc_179_, 5, v_cache_165_);
lean_ctor_set(v_reuseFailAlloc_179_, 6, v_recordedDeps_166_);
lean_ctor_set(v_reuseFailAlloc_179_, 7, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_179_, 8, v_infoState_168_);
lean_ctor_set(v_reuseFailAlloc_179_, 9, v_snapshotTasks_169_);
v___x_176_ = v_reuseFailAlloc_179_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; uint8_t v_tag_178_; 
v___x_177_ = lean_st_ref_put(v___y_153_, v___x_176_);
v_tag_178_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_178_};
return _res;
}
}
}
v___jp_181_:
{
lean_object* v_fileName_190_; lean_object* v_fileMap_191_; lean_object* v___x_192_; lean_object* v___y_193_; uint8_t v___y_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v_fileName_190_ = lean_ctor_get(v___y_184_, 0);
v_fileMap_191_ = lean_ctor_get(v___y_184_, 1);
v___x_192_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_138_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3(v___x_192_, v___y_141_, v___y_142_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_191_, 2);
v___x_195_ = l_Lean_FileMap_toPosition(v_fileMap_191_, v___y_185_);
lean_dec(v___y_185_);
v___x_196_ = l_Lean_FileMap_toPosition(v_fileMap_191_, v___y_189_);
lean_dec(v___y_189_);
v___x_197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
v___x_198_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___closed__0));
if (v___y_186_ == 0)
{
lean_dec_ref(v___y_182_);
v___y_145_ = v___x_198_;
v___y_146_ = v___x_195_;
v___y_147_ = v___x_197_;
v___y_148_ = v___y_187_;
v___y_149_ = v_fileName_190_;
v___y_150_ = v___y_193_;
v___y_151_ = v___y_188_;
v_toCold_152_ = v___y_183_;
v___y_153_ = v___y_142_;
goto v___jp_144_;
}
else
{
uint8_t v___x_199_; 
lean_inc(v___y_193_);
v___x_199_ = l_Lean_MessageData_hasTag(v___y_182_, v___y_193_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; uint8_t v_tag_201_; 
lean_dec_ref_known(v___x_197_, 1);
lean_dec_ref(v___x_195_);
lean_dec(v___y_193_);
v___x_200_ = lean_box(0);
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_201_};
return _res;
}
else
{
v___y_145_ = v___x_198_;
v___y_146_ = v___x_195_;
v___y_147_ = v___x_197_;
v___y_148_ = v___y_187_;
v___y_149_ = v_fileName_190_;
v___y_150_ = v___y_193_;
v___y_151_ = v___y_188_;
v_toCold_152_ = v___y_183_;
v___y_153_ = v___y_142_;
goto v___jp_144_;
}
}
}
v___jp_202_:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_Syntax_getTailPos_x3f(v___y_206_, v___y_207_);
lean_dec(v___y_206_);
if (!lean_is_scalar(v___x_210_))
{
lean_object* v_val_211_; 
v_val_211_ = lean_ctor_get(v___x_210_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v___x_210_, 1);
v___y_182_ = v___y_203_;
v___y_183_ = v___y_204_;
v___y_184_ = v___y_204_;
v___y_185_ = v___y_209_;
v___y_186_ = v___y_205_;
v___y_187_ = v___y_207_;
v___y_188_ = v___y_208_;
v___y_189_ = v_val_211_;
goto v___jp_181_;
}
else
{
lean_inc(v___y_209_);
v___y_182_ = v___y_203_;
v___y_183_ = v___y_204_;
v___y_184_ = v___y_204_;
v___y_185_ = v___y_209_;
v___y_186_ = v___y_205_;
v___y_187_ = v___y_207_;
v___y_188_ = v___y_208_;
v___y_189_ = v___y_209_;
goto v___jp_181_;
}
}
v___jp_212_:
{
lean_object* v_toCold_215_; lean_object* v_ref_216_; uint8_t v_suppressElabErrors_217_; lean_object* v___x_218_; lean_object* v___f_219_; lean_object* v_ref_220_; lean_object* v___x_221_; 
v_toCold_215_ = lean_ctor_get(v___y_141_, 0);
v_ref_216_ = lean_ctor_get(v___y_141_, 2);
v_suppressElabErrors_217_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*3 + 2);
v___x_218_ = lean_box(v_suppressElabErrors_217_);
v___f_219_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_219_, 0, v___x_218_);
v_ref_220_ = l_Lean_replaceRef(v_ref_137_, v_ref_216_);
v___x_221_ = l_Lean_Syntax_getPos_x3f(v_ref_220_, v___y_213_);
if (!lean_is_scalar(v___x_221_))
{
lean_object* v_val_223_; 
v_val_223_ = lean_ctor_get(v___x_221_, 0);
lean_inc(v_val_223_);
lean_dec_ref_known(v___x_221_, 1);
v___y_203_ = v___f_219_;
v___y_204_ = v_toCold_215_;
v___y_205_ = v_suppressElabErrors_217_;
v___y_206_ = v_ref_220_;
v___y_207_ = v___y_213_;
v___y_208_ = v___y_214_;
v___y_209_ = v_val_223_;
goto v___jp_202_;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = lean_unsigned_to_nat(0u);
v___y_203_ = v___f_219_;
v___y_204_ = v_toCold_215_;
v___y_205_ = v_suppressElabErrors_217_;
v___y_206_ = v_ref_220_;
v___y_207_ = v___y_213_;
v___y_208_ = v___y_214_;
v___y_209_ = v___x_222_;
goto v___jp_202_;
}
}
v___jp_225_:
{
uint8_t v___x_227_; uint8_t v___x_228_; 
v___x_227_ = 1;
v___x_228_ = l_Lean_instBEqMessageSeverity_beq(v_severity_139_, v___x_227_);
if (v___x_228_ == 0)
{
v___y_213_ = v___y_226_;
v___y_214_ = v_severity_139_;
goto v___jp_212_;
}
else
{
lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_229_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_141_);
v___x_230_ = l_Lean_warningAsError;
v___x_231_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(v___x_229_, v___x_230_);
lean_dec_ref(v___x_229_);
if (v___x_231_ == 0)
{
v___y_213_ = v___y_226_;
v___y_214_ = v_severity_139_;
goto v___jp_212_;
}
else
{
v___y_213_ = v___y_226_;
v___y_214_ = v___x_224_;
goto v___jp_212_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_236_, lean_object* v_msgData_237_, lean_object* v_severity_238_, lean_object* v_isSilent_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
uint8_t v_severity_boxed_243_; uint8_t v_isSilent_boxed_244_; lean_object* v_res_245_; 
v_severity_boxed_243_ = lean_unbox(v_severity_238_);
v_isSilent_boxed_244_ = lean_unbox(v_isSilent_239_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(v_ref_236_, v_msgData_237_, v_severity_boxed_243_, v_isSilent_boxed_244_, v___y_240_, v___y_241_);
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v_ref_236_);
return v_res_245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(lean_object* v_ref_246_, lean_object* v_msgData_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
uint8_t v___x_251_; uint8_t v___x_252_; 
v___x_251_ = 1;
v___x_252_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1(v_ref_246_, v_msgData_247_, v___x_251_, v___x_252_, v___y_248_, v___y_249_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0___boxed(lean_object* v_ref_255_, lean_object* v_msgData_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(v_ref_255_, v_msgData_256_, v___y_257_, v___y_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
lean_dec(v_ref_255_);
return v_res_260_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__0));
v___x_263_ = l_Lean_stringToMessageData(v___x_262_);
return v___x_263_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3(void){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; 
v___x_265_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__2));
v___x_266_ = l_Lean_stringToMessageData(v___x_265_);
return v___x_266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(lean_object* v_linterOption_267_, lean_object* v_stx_268_, lean_object* v_msg_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
lean_object* v_name_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_292_; 
v_name_273_ = lean_ctor_get(v_linterOption_267_, 0);
v_isSharedCheck_292_ = !lean_is_exclusive(v_linterOption_267_);
if (v_isSharedCheck_292_ == 0)
{
lean_object* v_unused_293_; 
v_unused_293_ = lean_ctor_get(v_linterOption_267_, 1);
lean_dec(v_unused_293_);
v___x_275_ = v_linterOption_267_;
v_isShared_276_ = v_isSharedCheck_292_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_name_273_);
lean_dec(v_linterOption_267_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_292_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_277_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1, &l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__1);
lean_inc(v_name_273_);
v___x_278_ = l_Lean_MessageData_ofName(v_name_273_);
if (v_isShared_276_ == 0)
{
lean_ctor_set_tag(v___x_275_, 8);
lean_ctor_set(v___x_275_, 1, v___x_278_);
lean_ctor_set(v___x_275_, 0, v___x_277_);
v___x_280_ = v___x_275_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_277_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v___x_278_);
v___x_280_ = v_reuseFailAlloc_291_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v_disable_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___y_289_; uint8_t v___y_290_; 
v___x_281_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3, &l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___closed__3);
v___x_282_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_280_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
v_disable_283_ = l_Lean_MessageData_note(v___x_282_);
v___x_284_ = l_Lean_Linter_linterMessageTag;
v___x_285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_285_, 0, v_msg_269_);
lean_ctor_set(v___x_285_, 1, v_disable_283_);
v___x_286_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_284_);
lean_ctor_set(v___x_286_, 1, v___x_285_);
v___x_287_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_287_, 0, v_name_273_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
lean_inc(v_stx_268_);
v___x_288_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_288_, 0, v_stx_268_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0(v_stx_268_, v___x_288_, v___y_270_, v___y_271_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
lean_dec(v_stx_268_);
struct lean_results_1 _res = {v___y_289_, v___y_290_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0___boxed(lean_object* v_linterOption_294_, lean_object* v_stx_295_, lean_object* v_msg_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v_res_300_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(v_linterOption_294_, v_stx_295_, v_msg_296_, v___y_297_, v___y_298_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
return v_res_300_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__2));
v___x_306_ = l_Lean_stringToMessageData(v___x_305_);
return v___x_306_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__12));
v___x_324_ = l_Lean_stringToMessageData(v___x_323_);
return v___x_324_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__13);
v___x_326_ = l_Lean_MessageData_note(v___x_325_);
return v___x_326_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__15));
v___x_329_ = l_Lean_stringToMessageData(v___x_328_);
return v___x_329_;
}
}
static lean_object* _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_331_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__17));
v___x_332_ = l_Lean_stringToMessageData(v___x_331_);
return v___x_332_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused(lean_object* v_stx_333_, lean_object* v_i_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v_hint_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v_simpArgs_350_; lean_object* v___y_352_; lean_object* v___y_353_; lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_348_ = lean_box(0);
v___x_349_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__1));
v_simpArgs_350_ = l_Lean_Elab_Tactic_getSimpParams(v_stx_333_);
v___x_387_ = lean_array_get_size(v_simpArgs_350_);
v___x_388_ = lean_nat_dec_lt(v_i_334_, v___x_387_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
lean_dec_ref(v_simpArgs_350_);
v___x_389_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__16);
v___x_390_ = l_Nat_reprFast(v_i_334_);
v___x_391_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
v___x_392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
v___x_393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_389_);
lean_ctor_set(v___x_393_, 1, v___x_392_);
v___x_394_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__18);
v___x_395_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_393_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = l_Lean_MessageData_ofSyntax(v_stx_333_);
v___x_397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_395_);
lean_ctor_set(v___x_397_, 1, v___x_396_);
return l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(v___x_397_, v_a_335_, v_a_336_);
}
else
{
v___y_352_ = v_a_335_;
v___y_353_ = v_a_336_;
goto v___jp_351_;
}
v___jp_338_:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = l_Lean_Elab_Tactic_linter_unusedSimpArgs;
v___x_345_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_345_, 0, v___y_340_);
lean_ctor_set(v___x_345_, 1, v_hint_341_);
return l_Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0(v___x_344_, v___y_339_, v___x_345_, v___y_342_, v___y_343_);
}
v___jp_351_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v_argStx_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v_msg_360_; lean_object* v_otherArgs_361_; lean_object* v___y_362_; uint8_t v___y_363_; 
v___x_354_ = lean_array_get_size(v_simpArgs_350_);
v___x_355_ = lean_unsigned_to_nat(0u);
v_argStx_356_ = lean_array_get(v___x_348_, v_simpArgs_350_, v_i_334_);
v___x_357_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__3);
lean_inc(v_argStx_356_);
v___x_358_ = l_Lean_MessageData_ofSyntax(v_argStx_356_);
v___x_359_ = l_Lean_indentD(v___x_358_);
v_msg_360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msg_360_, 0, v___x_357_);
lean_ctor_set(v_msg_360_, 1, v___x_359_);
v_otherArgs_361_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__4));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(v___x_354_, v_i_334_, v_simpArgs_350_, v___x_355_, v_otherArgs_361_);
v___y_362_ = _res.v0;
v___y_363_ = _res.v1;
}
lean_dec_ref(v_simpArgs_350_);
if (v___y_363_ == 0)
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___y_376_; uint8_t v___y_377_; 
lean_inc(v_stx_333_);
v___x_364_ = l_Lean_Elab_Tactic_setSimpParams(v_stx_333_, v___y_362_);
lean_dec(v___y_362_);
v___x_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_365_, 0, v___x_349_);
lean_ctor_set(v___x_365_, 1, v___x_364_);
v___x_366_ = lean_box(0);
v___x_367_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_367_, 0, v___x_365_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
lean_ctor_set(v___x_367_, 2, v___x_366_);
lean_ctor_set(v___x_367_, 3, v___x_366_);
lean_ctor_set(v___x_367_, 4, v___x_366_);
lean_ctor_set(v___x_367_, 5, v___x_366_);
v___x_368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_368_, 0, v_stx_333_);
v___x_369_ = 4;
v___x_370_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_370_, 0, v___x_367_);
lean_ctor_set(v___x_370_, 1, v___x_368_);
lean_ctor_set(v___x_370_, 2, v___x_366_);
lean_ctor_set_uint8(v___x_370_, sizeof(void*)*3, v___x_369_);
v___x_371_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__7));
v___x_372_ = lean_unsigned_to_nat(1u);
v___x_373_ = lean_mk_empty_array_with_capacity(v___x_372_);
v___x_374_ = lean_array_push(v___x_373_, v___x_370_);
v___x_375_ = 0;
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_371_, v___x_374_, v___x_366_, v___x_366_, v___x_375_, v___y_352_, v___y_353_);
v___y_376_ = _res.v0;
v___y_377_ = _res.v1;
}
lean_dec_ref(v___x_374_);
if (v___y_377_ == 0)
{
lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
lean_inc(v_argStx_356_);
v___x_378_ = l_Lean_Syntax_getKind(v_argStx_356_);
v___x_379_ = ((lean_object*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__11));
v___x_380_ = lean_name_eq(v___x_378_, v___x_379_);
lean_dec(v___x_378_);
if (v___x_380_ == 0)
{
v___y_339_ = v_argStx_356_;
v___y_340_ = v_msg_360_;
v_hint_341_ = v___y_376_;
v___y_342_ = v___y_352_;
v___y_343_ = v___y_353_;
goto v___jp_338_;
}
else
{
lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_381_ = l_Lean_Syntax_getArg(v_argStx_356_, v___x_372_);
v___x_382_ = l_Lean_Syntax_isNone(v___x_381_);
lean_dec(v___x_381_);
if (v___x_382_ == 0)
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = lean_obj_once(&l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14, &l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14_once, _init_l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___closed__14);
v___x_384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_384_, 0, v___y_376_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
v___y_339_ = v_argStx_356_;
v___y_340_ = v_msg_360_;
v_hint_341_ = v___x_384_;
v___y_342_ = v___y_352_;
v___y_343_ = v___y_353_;
goto v___jp_338_;
}
else
{
v___y_339_ = v_argStx_356_;
v___y_340_ = v_msg_360_;
v_hint_341_ = v___y_376_;
v___y_342_ = v___y_352_;
v___y_343_ = v___y_353_;
goto v___jp_338_;
}
}
}
else
{
uint8_t v_tag_385_; 
lean_dec_ref_known(v_msg_360_, 2);
lean_dec(v_argStx_356_);
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_376_, v_tag_385_};
return _res;
}
}
else
{
uint8_t v_tag_386_; 
lean_dec_ref_known(v_msg_360_, 2);
lean_dec(v_argStx_356_);
lean_dec(v_stx_333_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_362_, v_tag_386_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed(lean_object* v_stx_400_, lean_object* v_i_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused(v_stx_400_, v_i_401_, v_a_402_, v_a_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
lean_dec(v_a_403_);
lean_dec_ref(v_a_402_);
lean_dec(v_i_401_);
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1(lean_object* v_upperBound_406_, lean_object* v_i_407_, lean_object* v_simpArgs_408_, lean_object* v_inst_409_, lean_object* v_R_410_, lean_object* v_a_411_, lean_object* v_b_412_, lean_object* v_c_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___redArg(v_upperBound_406_, v_i_407_, v_simpArgs_408_, v_a_411_, v_b_412_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1___boxed(lean_object* v_upperBound_419_, lean_object* v_i_420_, lean_object* v_simpArgs_421_, lean_object* v_inst_422_, lean_object* v_R_423_, lean_object* v_a_424_, lean_object* v_b_425_, lean_object* v_c_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_){
_start:
{
lean_object* v_res_430_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__1(v_upperBound_419_, v_i_420_, v_simpArgs_421_, v_inst_422_, v_R_423_, v_a_424_, v_b_425_, v_c_426_, v___y_427_, v___y_428_);
v_res_430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_430_, 0, _res.v0);
}
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
lean_dec_ref(v_simpArgs_421_);
lean_dec(v_i_420_);
lean_dec(v_upperBound_419_);
return v_res_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2(lean_object* v_00_u03b1_431_, lean_object* v_msg_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___redArg(v_msg_432_, v___y_433_, v___y_434_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2___boxed(lean_object* v_00_u03b1_438_, lean_object* v_msg_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
lean_object* v_res_443_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2(v_00_u03b1_438_, v_msg_439_, v___y_440_, v___y_441_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
return v_res_443_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_unusedSimpArgs___lam__0(lean_object* v_x1_444_, lean_object* v_x2_445_){
_start:
{
lean_object* v_fst_446_; lean_object* v_fst_447_; lean_object* v_start_448_; lean_object* v_start_449_; uint8_t v___x_450_; 
v_fst_446_ = lean_ctor_get(v_x1_444_, 0);
v_fst_447_ = lean_ctor_get(v_x2_445_, 0);
v_start_448_ = lean_ctor_get(v_fst_446_, 0);
v_start_449_ = lean_ctor_get(v_fst_447_, 0);
v___x_450_ = lean_nat_dec_lt(v_start_448_, v_start_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__0___boxed(lean_object* v_x1_451_, lean_object* v_x2_452_){
_start:
{
uint8_t v_res_453_; lean_object* v_r_454_; 
v_res_453_ = l_Lean_Linter_unusedSimpArgs___lam__0(v_x1_451_, v_x2_452_);
lean_dec_ref(v_x2_452_);
lean_dec_ref(v_x1_451_);
v_r_454_ = lean_box(v_res_453_);
return v_r_454_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(lean_object* v_upperBound_455_, lean_object* v_snd_456_, lean_object* v_fst_457_, lean_object* v_a_458_, lean_object* v_b_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
lean_object* v_a_464_; uint8_t v___x_469_; 
v___x_469_ = lean_nat_dec_lt(v_a_458_, v_upperBound_455_);
if (v___x_469_ == 0)
{
uint8_t v_tag_470_; 
lean_dec(v_a_458_);
lean_dec(v_fst_457_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_b_459_, v_tag_470_};
return _res;
}
else
{
uint8_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_471_ = 0;
v___x_472_ = lean_box(0);
v___x_473_ = lean_box(v___x_471_);
v___x_474_ = lean_array_get(v___x_473_, v_snd_456_, v_a_458_);
lean_dec(v___x_473_);
v___x_475_ = lean_unbox(v___x_474_);
lean_dec(v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___y_477_; uint8_t v___y_478_; 
lean_inc(v_a_458_);
lean_inc(v_fst_457_);
v___x_476_ = lean_alloc_closure((void*)(l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused___boxed), 5, 2);
lean_closure_set(v___x_476_, 0, v_fst_457_);
lean_closure_set(v___x_476_, 1, v_a_458_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftCoreM___redArg(v___x_476_, v___y_460_, v___y_461_);
v___y_477_ = _res.v0;
v___y_478_ = _res.v1;
}
if (v___y_478_ == 0)
{
lean_dec(v___y_477_);
v_a_464_ = v___x_472_;
goto v___jp_463_;
}
else
{
lean_dec(v_a_458_);
lean_dec(v_fst_457_);
struct lean_results_1 _res = {v___y_477_, v___y_478_};
return _res;
}
}
else
{
v_a_464_ = v___x_472_;
goto v___jp_463_;
}
}
v___jp_463_:
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = lean_unsigned_to_nat(1u);
v___x_466_ = lean_nat_add(v_a_458_, v___x_465_);
lean_dec(v_a_458_);
v_a_458_ = v___x_466_;
v_b_459_ = v_a_464_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg___boxed(lean_object* v_upperBound_479_, lean_object* v_snd_480_, lean_object* v_fst_481_, lean_object* v_a_482_, lean_object* v_b_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
lean_object* v_res_487_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(v_upperBound_479_, v_snd_480_, v_fst_481_, v_a_482_, v_b_483_, v___y_484_, v___y_485_);
v_res_487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_487_, 0, _res.v0);
}
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec_ref(v_snd_480_);
lean_dec(v_upperBound_479_);
return v_res_487_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(lean_object* v_as_488_, size_t v_sz_489_, size_t v_i_490_, lean_object* v_b_491_, lean_object* v___y_492_, lean_object* v___y_493_){
_start:
{
uint8_t v___x_495_; 
v___x_495_ = lean_usize_dec_lt(v_i_490_, v_sz_489_);
if (v___x_495_ == 0)
{
uint8_t v_tag_496_; 
v_tag_496_ = 0;
struct lean_results_1 _res = {v_b_491_, v_tag_496_};
return _res;
}
else
{
lean_object* v_a_497_; lean_object* v_snd_498_; lean_object* v_fst_499_; lean_object* v_snd_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___y_504_; uint8_t v___y_505_; 
v_a_497_ = lean_array_uget_borrowed(v_as_488_, v_i_490_);
v_snd_498_ = lean_ctor_get(v_a_497_, 1);
v_fst_499_ = lean_ctor_get(v_snd_498_, 0);
v_snd_500_ = lean_ctor_get(v_snd_498_, 1);
v___x_501_ = lean_box(0);
v___x_502_ = lean_array_get_size(v_snd_500_);
v___x_503_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_499_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(v___x_502_, v_snd_500_, v_fst_499_, v___x_503_, v___x_501_, v___y_492_, v___y_493_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
if (v___y_505_ == 0)
{
size_t v___x_506_; size_t v___x_507_; 
lean_dec(v___y_504_);
v___x_506_ = ((size_t)1ULL);
v___x_507_ = lean_usize_add(v_i_490_, v___x_506_);
v_i_490_ = v___x_507_;
v_b_491_ = v___x_501_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_504_, v___y_505_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8___boxed(lean_object* v_as_510_, lean_object* v_sz_511_, lean_object* v_i_512_, lean_object* v_b_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
size_t v_sz_boxed_517_; size_t v_i_boxed_518_; lean_object* v_res_519_; 
v_sz_boxed_517_ = lean_unbox_usize(v_sz_511_);
lean_dec(v_sz_511_);
v_i_boxed_518_ = lean_unbox_usize(v_i_512_);
lean_dec(v_i_512_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(v_as_510_, v_sz_boxed_517_, v_i_boxed_518_, v_b_513_, v___y_514_, v___y_515_);
v_res_519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_519_, 0, _res.v0);
}
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec_ref(v_as_510_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(lean_object* v_x_520_, lean_object* v_x_521_){
_start:
{
if (!lean_is_scalar(v_x_521_))
{
lean_object* v_key_522_; lean_object* v_value_523_; lean_object* v_tail_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_key_522_ = lean_ctor_get(v_x_521_, 0);
v_value_523_ = lean_ctor_get(v_x_521_, 1);
v_tail_524_ = lean_ctor_get(v_x_521_, 2);
lean_inc(v_value_523_);
lean_inc(v_key_522_);
v___x_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_525_, 0, v_key_522_);
lean_ctor_set(v___x_525_, 1, v_value_523_);
v___x_526_ = lean_array_push(v_x_520_, v___x_525_);
v_x_520_ = v___x_526_;
v_x_521_ = v_tail_524_;
goto _start;
}
else
{
return v_x_520_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10___boxed(lean_object* v_x_528_, lean_object* v_x_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(v_x_528_, v_x_529_);
lean_dec(v_x_529_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(lean_object* v_as_531_, size_t v_i_532_, size_t v_stop_533_, lean_object* v_b_534_){
_start:
{
uint8_t v___x_535_; 
v___x_535_ = lean_usize_dec_eq(v_i_532_, v_stop_533_);
if (v___x_535_ == 0)
{
lean_object* v___x_536_; lean_object* v___x_537_; size_t v___x_538_; size_t v___x_539_; 
v___x_536_ = lean_array_uget_borrowed(v_as_531_, v_i_532_);
v___x_537_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_unusedSimpArgs_spec__10(v_b_534_, v___x_536_);
v___x_538_ = ((size_t)1ULL);
v___x_539_ = lean_usize_add(v_i_532_, v___x_538_);
v_i_532_ = v___x_539_;
v_b_534_ = v___x_537_;
goto _start;
}
else
{
return v_b_534_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11___boxed(lean_object* v_as_541_, lean_object* v_i_542_, lean_object* v_stop_543_, lean_object* v_b_544_){
_start:
{
size_t v_i_boxed_545_; size_t v_stop_boxed_546_; lean_object* v_res_547_; 
v_i_boxed_545_ = lean_unbox_usize(v_i_542_);
lean_dec(v_i_542_);
v_stop_boxed_546_ = lean_unbox_usize(v_stop_543_);
lean_dec(v_stop_543_);
v_res_547_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(v_as_541_, v_i_boxed_545_, v_stop_boxed_546_, v_b_544_);
lean_dec_ref(v_as_541_);
return v_res_547_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_548_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_549_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_548_);
return v___x_549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(lean_object* v_o_550_, lean_object* v___y_551_){
_start:
{
lean_object* v___x_553_; lean_object* v_env_554_; lean_object* v___x_555_; lean_object* v_toEnvExtension_556_; lean_object* v_asyncMode_557_; lean_object* v___x_558_; uint8_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_state_562_; lean_object* v_merged_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_571_; 
v___x_553_ = lean_st_ref_get(v___y_551_);
v_env_554_ = lean_ctor_get(v___x_553_, 0);
lean_inc_ref(v_env_554_);
lean_dec(v___x_553_);
v___x_555_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_556_ = lean_ctor_get(v___x_555_, 0);
v_asyncMode_557_ = lean_ctor_get(v_toEnvExtension_556_, 2);
v___x_558_ = lean_box(0);
v___x_559_ = 0;
v___x_560_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___closed__0);
v___x_561_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_560_, v_toEnvExtension_556_, v_env_554_, v_asyncMode_557_, v___x_558_, v___x_559_);
lean_dec_ref(v_env_554_);
v_state_562_ = lean_ctor_get(v___x_561_, 1);
lean_inc(v_state_562_);
lean_dec(v___x_561_);
v_merged_563_ = lean_ctor_get(v_state_562_, 0);
v_isSharedCheck_571_ = !lean_is_exclusive(v_state_562_);
if (v_isSharedCheck_571_ == 0)
{
lean_object* v_unused_572_; 
v_unused_572_ = lean_ctor_get(v_state_562_, 1);
lean_dec(v_unused_572_);
v___x_565_ = v_state_562_;
v_isShared_566_ = v_isSharedCheck_571_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_merged_563_);
lean_dec(v_state_562_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_571_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_568_; 
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 1, v_merged_563_);
lean_ctor_set(v___x_565_, 0, v_o_550_);
v___x_568_ = v___x_565_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_o_550_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_merged_563_);
v___x_568_ = v_reuseFailAlloc_570_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
uint8_t v_tag_569_; 
v_tag_569_ = 0;
struct lean_results_1 _res = {v___x_568_, v_tag_569_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg___boxed(lean_object* v_o_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
lean_object* v_res_576_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(v_o_573_, v___y_574_);
v_res_576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_576_, 0, _res.v0);
}
lean_dec(v___y_574_);
return v_res_576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v_scopes_582_; lean_object* v___x_583_; lean_object* v_opts_584_; 
v___x_580_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_581_ = lean_st_ref_get(v___y_578_);
v_scopes_582_ = lean_ctor_get(v___x_581_, 2);
lean_inc(v_scopes_582_);
lean_dec(v___x_581_);
v___x_583_ = l_List_head_x21___redArg(v___x_580_, v_scopes_582_);
lean_dec(v_scopes_582_);
v_opts_584_ = lean_ctor_get(v___x_583_, 1);
lean_inc_ref(v_opts_584_);
lean_dec(v___x_583_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(v_opts_584_, v___y_578_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0___boxed(lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v_res_590_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(v___y_587_, v___y_588_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(lean_object* v_a_591_, lean_object* v_x_592_){
_start:
{
if (!lean_is_scalar(v_x_592_))
{
lean_object* v_key_594_; lean_object* v_value_595_; lean_object* v_tail_596_; uint8_t v___x_597_; 
v_key_594_ = lean_ctor_get(v_x_592_, 0);
v_value_595_ = lean_ctor_get(v_x_592_, 1);
v_tail_596_ = lean_ctor_get(v_x_592_, 2);
v___x_597_ = l_Lean_Syntax_instBEqRange_beq(v_key_594_, v_a_591_);
if (v___x_597_ == 0)
{
v_x_592_ = v_tail_596_;
goto _start;
}
else
{
lean_object* v___x_599_; 
lean_inc(v_value_595_);
v___x_599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_599_, 0, v_value_595_);
return v___x_599_;
}
}
else
{
lean_object* v___x_593_; 
v___x_593_ = lean_box(0);
return v___x_593_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg___boxed(lean_object* v_a_600_, lean_object* v_x_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(v_a_600_, v_x_601_);
lean_dec(v_x_601_);
lean_dec_ref(v_a_600_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(lean_object* v_m_603_, lean_object* v_a_604_){
_start:
{
lean_object* v_buckets_605_; lean_object* v___x_606_; uint64_t v___x_607_; uint64_t v___x_608_; uint64_t v___x_609_; uint64_t v_fold_610_; uint64_t v___x_611_; uint64_t v___x_612_; uint64_t v___x_613_; size_t v___x_614_; size_t v___x_615_; size_t v___x_616_; size_t v___x_617_; size_t v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v_buckets_605_ = lean_ctor_get(v_m_603_, 1);
v___x_606_ = lean_array_get_size(v_buckets_605_);
v___x_607_ = l_Lean_Syntax_instHashableRange_hash(v_a_604_);
v___x_608_ = 32ULL;
v___x_609_ = lean_uint64_shift_right(v___x_607_, v___x_608_);
v_fold_610_ = lean_uint64_xor(v___x_607_, v___x_609_);
v___x_611_ = 16ULL;
v___x_612_ = lean_uint64_shift_right(v_fold_610_, v___x_611_);
v___x_613_ = lean_uint64_xor(v_fold_610_, v___x_612_);
v___x_614_ = lean_uint64_to_usize(v___x_613_);
v___x_615_ = lean_usize_of_nat(v___x_606_);
v___x_616_ = ((size_t)1ULL);
v___x_617_ = lean_usize_sub(v___x_615_, v___x_616_);
v___x_618_ = lean_usize_land(v___x_614_, v___x_617_);
v___x_619_ = lean_array_uget_borrowed(v_buckets_605_, v___x_618_);
v___x_620_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(v_a_604_, v___x_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg___boxed(lean_object* v_m_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(v_m_621_, v_a_622_);
lean_dec_ref(v_a_622_);
lean_dec_ref(v_m_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(uint8_t v___x_624_, lean_object* v_as_625_, lean_object* v_bs_626_, lean_object* v_i_627_, lean_object* v_cs_628_){
_start:
{
uint8_t v___y_630_; lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_636_ = lean_array_get_size(v_as_625_);
v___x_637_ = lean_nat_dec_lt(v_i_627_, v___x_636_);
if (v___x_637_ == 0)
{
lean_dec(v_i_627_);
return v_cs_628_;
}
else
{
lean_object* v___x_638_; uint8_t v___x_639_; 
v___x_638_ = lean_array_get_size(v_bs_626_);
v___x_639_ = lean_nat_dec_lt(v_i_627_, v___x_638_);
if (v___x_639_ == 0)
{
lean_dec(v_i_627_);
return v_cs_628_;
}
else
{
lean_object* v_a_640_; uint8_t v___x_641_; 
v_a_640_ = lean_array_fget_borrowed(v_as_625_, v_i_627_);
v___x_641_ = lean_unbox(v_a_640_);
if (v___x_641_ == 0)
{
lean_object* v_b_642_; uint8_t v___x_643_; 
v_b_642_ = lean_array_fget_borrowed(v_bs_626_, v_i_627_);
v___x_643_ = lean_unbox(v_b_642_);
v___y_630_ = v___x_643_;
goto v___jp_629_;
}
else
{
v___y_630_ = v___x_624_;
goto v___jp_629_;
}
}
}
v___jp_629_:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_631_ = lean_unsigned_to_nat(1u);
v___x_632_ = lean_nat_add(v_i_627_, v___x_631_);
lean_dec(v_i_627_);
v___x_633_ = lean_box(v___y_630_);
v___x_634_ = lean_array_push(v_cs_628_, v___x_633_);
v_i_627_ = v___x_632_;
v_cs_628_ = v___x_634_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3___boxed(lean_object* v___x_644_, lean_object* v_as_645_, lean_object* v_bs_646_, lean_object* v_i_647_, lean_object* v_cs_648_){
_start:
{
uint8_t v___x_11815__boxed_649_; lean_object* v_res_650_; 
v___x_11815__boxed_649_ = lean_unbox(v___x_644_);
v_res_650_ = l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(v___x_11815__boxed_649_, v_as_645_, v_bs_646_, v_i_647_, v_cs_648_);
lean_dec_ref(v_bs_646_);
lean_dec_ref(v_as_645_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(lean_object* v_msgData_651_, lean_object* v___y_652_){
_start:
{
lean_object* v___x_654_; lean_object* v_env_655_; uint8_t v___x_656_; lean_object* v_env_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v_scopes_660_; lean_object* v___x_661_; lean_object* v_opts_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v_tag_669_; 
v___x_654_ = lean_st_ref_get(v___y_652_);
v_env_655_ = lean_ctor_get(v___x_654_, 0);
lean_inc_ref(v_env_655_);
lean_dec(v___x_654_);
v___x_656_ = 0;
v_env_657_ = l_Lean_Environment_setRecordingDeps(v_env_655_, v___x_656_);
v___x_658_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_659_ = lean_st_ref_get(v___y_652_);
v_scopes_660_ = lean_ctor_get(v___x_659_, 2);
lean_inc(v_scopes_660_);
lean_dec(v___x_659_);
v___x_661_ = l_List_head_x21___redArg(v___x_658_, v_scopes_660_);
lean_dec(v_scopes_660_);
v_opts_662_ = lean_ctor_get(v___x_661_, 1);
lean_inc_ref(v_opts_662_);
lean_dec(v___x_661_);
v___x_663_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__2);
v___x_664_ = lean_unsigned_to_nat(32u);
v___x_665_ = lean_mk_empty_array_with_capacity(v___x_664_);
lean_dec_ref(v___x_665_);
v___x_666_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__2_spec__3___closed__5);
v___x_667_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_667_, 0, v_env_657_);
lean_ctor_set(v___x_667_, 1, v___x_663_);
lean_ctor_set(v___x_667_, 2, v___x_666_);
lean_ctor_set(v___x_667_, 3, v_opts_662_);
v___x_668_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_667_);
lean_ctor_set(v___x_668_, 1, v_msgData_651_);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg___boxed(lean_object* v_msgData_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(v_msgData_670_, v___y_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v___y_671_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22(lean_object* v_x_681_, lean_object* v_x_682_){
_start:
{
if (!lean_is_scalar(v_x_682_))
{
lean_object* v_head_683_; lean_object* v_tail_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_706_; 
v_head_683_ = lean_ctor_get(v_x_682_, 0);
v_tail_684_ = lean_ctor_get(v_x_682_, 1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_x_682_);
if (v_isSharedCheck_706_ == 0)
{
v___x_686_ = v_x_682_;
v_isShared_687_ = v_isSharedCheck_706_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_tail_684_);
lean_inc(v_head_683_);
lean_dec(v_x_682_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_706_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v_before_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_704_; 
v_before_688_ = lean_ctor_get(v_head_683_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v_head_683_);
if (v_isSharedCheck_704_ == 0)
{
lean_object* v_unused_705_; 
v_unused_705_ = lean_ctor_get(v_head_683_, 1);
lean_dec(v_unused_705_);
v___x_690_ = v_head_683_;
v_isShared_691_ = v_isSharedCheck_704_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_before_688_);
lean_dec(v_head_683_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_704_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_692_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0));
if (v_isShared_691_ == 0)
{
lean_ctor_set_tag(v___x_690_, 8);
lean_ctor_set(v___x_690_, 1, v___x_692_);
lean_ctor_set(v___x_690_, 0, v_x_681_);
v___x_694_ = v___x_690_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_x_681_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v___x_692_);
v___x_694_ = v_reuseFailAlloc_703_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
v___x_695_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__3));
if (v_isShared_687_ == 0)
{
lean_ctor_set_tag(v___x_686_, 8);
lean_ctor_set(v___x_686_, 1, v___x_695_);
lean_ctor_set(v___x_686_, 0, v___x_694_);
v___x_697_ = v___x_686_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v___x_695_);
v___x_697_ = v_reuseFailAlloc_702_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_698_ = l_Lean_MessageData_ofSyntax(v_before_688_);
v___x_699_ = l_Lean_indentD(v___x_698_);
v___x_700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_697_);
lean_ctor_set(v___x_700_, 1, v___x_699_);
v_x_681_ = v___x_700_;
v_x_682_ = v_tail_684_;
goto _start;
}
}
}
}
}
else
{
return v_x_681_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(lean_object* v_msgData_712_, lean_object* v_macroStack_713_, lean_object* v___y_714_){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v_scopes_718_; lean_object* v___x_719_; lean_object* v_opts_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_716_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_717_ = lean_st_ref_get(v___y_714_);
v_scopes_718_ = lean_ctor_get(v___x_717_, 2);
lean_inc(v_scopes_718_);
lean_dec(v___x_717_);
v___x_719_ = l_List_head_x21___redArg(v___x_716_, v_scopes_718_);
lean_dec(v_scopes_718_);
v_opts_720_ = lean_ctor_get(v___x_719_, 1);
lean_inc_ref(v_opts_720_);
lean_dec(v___x_719_);
v___x_721_ = l_Lean_Elab_pp_macroStack;
v___x_722_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_warnUnused_spec__0_spec__0_spec__1_spec__5(v_opts_720_, v___x_721_);
lean_dec_ref(v_opts_720_);
if (v___x_722_ == 0)
{
uint8_t v_tag_723_; 
lean_dec(v_macroStack_713_);
v_tag_723_ = 0;
struct lean_results_1 _res = {v_msgData_712_, v_tag_723_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_713_))
{
lean_object* v_head_725_; lean_object* v_after_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_741_; 
v_head_725_ = lean_ctor_get(v_macroStack_713_, 0);
lean_inc(v_head_725_);
v_after_726_ = lean_ctor_get(v_head_725_, 1);
v_isSharedCheck_741_ = !lean_is_exclusive(v_head_725_);
if (v_isSharedCheck_741_ == 0)
{
lean_object* v_unused_742_; 
v_unused_742_ = lean_ctor_get(v_head_725_, 0);
lean_dec(v_unused_742_);
v___x_728_ = v_head_725_;
v_isShared_729_ = v_isSharedCheck_741_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_after_726_);
lean_dec(v_head_725_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_741_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_730_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22___closed__0));
if (v_isShared_729_ == 0)
{
lean_ctor_set_tag(v___x_728_, 8);
lean_ctor_set(v___x_728_, 1, v___x_730_);
lean_ctor_set(v___x_728_, 0, v_msgData_712_);
v___x_732_ = v___x_728_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_msgData_712_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v___x_730_);
v___x_732_ = v_reuseFailAlloc_740_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v_msgData_737_; lean_object* v___x_738_; uint8_t v_tag_739_; 
v___x_733_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___closed__2));
v___x_734_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_732_);
lean_ctor_set(v___x_734_, 1, v___x_733_);
v___x_735_ = l_Lean_MessageData_ofSyntax(v_after_726_);
v___x_736_ = l_Lean_indentD(v___x_735_);
v_msgData_737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_737_, 0, v___x_734_);
lean_ctor_set(v_msgData_737_, 1, v___x_736_);
v___x_738_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12_spec__22(v_msgData_737_, v_macroStack_713_);
v_tag_739_ = 0;
struct lean_results_1 _res = {v___x_738_, v_tag_739_};
return _res;
}
}
}
else
{
uint8_t v_tag_724_; 
v_tag_724_ = 0;
struct lean_results_1 _res = {v_msgData_712_, v_tag_724_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg___boxed(lean_object* v_msgData_743_, lean_object* v_macroStack_744_, lean_object* v___y_745_, lean_object* v___y_746_){
_start:
{
lean_object* v_res_747_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(v_msgData_743_, v_macroStack_744_, v___y_745_);
v_res_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_747_, 0, _res.v0);
}
lean_dec(v___y_745_);
return v_res_747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(lean_object* v_msg_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
lean_object* v___y_752_; uint8_t v___y_753_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_749_);
v___y_752_ = _res.v0;
v___y_753_ = _res.v1;
}
if (v___y_753_ == 0)
{
lean_object* v_macroStack_754_; lean_object* v___x_755_; lean_object* v___y_756_; uint8_t v___y_757_; lean_object* v___y_758_; uint8_t v___y_759_; lean_object* v___x_760_; uint8_t v_tag_761_; 
v_macroStack_754_ = lean_ctor_get(v___y_749_, 4);
v___x_755_ = l_Lean_Elab_getBetterRef(v___y_752_, v_macroStack_754_);
lean_dec(v___y_752_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(v_msg_748_, v___y_750_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
lean_inc(v_macroStack_754_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(v___y_756_, v_macroStack_754_, v___y_750_);
v___y_758_ = _res.v0;
v___y_759_ = _res.v1;
}
v___x_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_755_);
lean_ctor_set(v___x_760_, 1, v___y_758_);
v_tag_761_ = 1;
struct lean_results_1 _res = {v___x_760_, v_tag_761_};
return _res;
}
else
{
uint8_t v_tag_762_; 
lean_dec_ref(v_msg_748_);
v_tag_762_ = 1;
struct lean_results_1 _res = {v___y_752_, v_tag_762_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg___boxed(lean_object* v_msg_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
lean_object* v_res_767_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(v_msg_763_, v___y_764_, v___y_765_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
return v_res_767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(lean_object* v_ref_768_, lean_object* v_msg_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v___y_773_; uint8_t v___y_774_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_770_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
lean_object* v_fileName_775_; lean_object* v_fileMap_776_; lean_object* v_currRecDepth_777_; lean_object* v_cmdPos_778_; lean_object* v_macroStack_779_; lean_object* v_quotContext_x3f_780_; lean_object* v_currMacroScope_781_; lean_object* v_snap_x3f_782_; lean_object* v_cancelTk_x3f_783_; uint8_t v_suppressElabErrors_784_; uint8_t v_checkDeprecated_785_; lean_object* v_ref_786_; lean_object* v___x_787_; lean_object* v___y_788_; uint8_t v___y_789_; 
v_fileName_775_ = lean_ctor_get(v___y_770_, 0);
v_fileMap_776_ = lean_ctor_get(v___y_770_, 1);
v_currRecDepth_777_ = lean_ctor_get(v___y_770_, 2);
v_cmdPos_778_ = lean_ctor_get(v___y_770_, 3);
v_macroStack_779_ = lean_ctor_get(v___y_770_, 4);
v_quotContext_x3f_780_ = lean_ctor_get(v___y_770_, 5);
v_currMacroScope_781_ = lean_ctor_get(v___y_770_, 6);
v_snap_x3f_782_ = lean_ctor_get(v___y_770_, 8);
v_cancelTk_x3f_783_ = lean_ctor_get(v___y_770_, 9);
v_suppressElabErrors_784_ = lean_ctor_get_uint8(v___y_770_, sizeof(void*)*10);
v_checkDeprecated_785_ = lean_ctor_get_uint8(v___y_770_, sizeof(void*)*10 + 1);
v_ref_786_ = l_Lean_replaceRef(v_ref_768_, v___y_773_);
lean_dec(v___y_773_);
lean_inc(v_cancelTk_x3f_783_);
lean_inc(v_snap_x3f_782_);
lean_inc(v_currMacroScope_781_);
lean_inc(v_quotContext_x3f_780_);
lean_inc(v_macroStack_779_);
lean_inc(v_cmdPos_778_);
lean_inc(v_currRecDepth_777_);
lean_inc_ref(v_fileMap_776_);
lean_inc_ref(v_fileName_775_);
v___x_787_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_787_, 0, v_fileName_775_);
lean_ctor_set(v___x_787_, 1, v_fileMap_776_);
lean_ctor_set(v___x_787_, 2, v_currRecDepth_777_);
lean_ctor_set(v___x_787_, 3, v_cmdPos_778_);
lean_ctor_set(v___x_787_, 4, v_macroStack_779_);
lean_ctor_set(v___x_787_, 5, v_quotContext_x3f_780_);
lean_ctor_set(v___x_787_, 6, v_currMacroScope_781_);
lean_ctor_set(v___x_787_, 7, v_ref_786_);
lean_ctor_set(v___x_787_, 8, v_snap_x3f_782_);
lean_ctor_set(v___x_787_, 9, v_cancelTk_x3f_783_);
lean_ctor_set_uint8(v___x_787_, sizeof(void*)*10, v_suppressElabErrors_784_);
lean_ctor_set_uint8(v___x_787_, sizeof(void*)*10 + 1, v_checkDeprecated_785_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(v_msg_769_, v___x_787_, v___y_771_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
lean_dec_ref_known(v___x_787_, 10);
struct lean_results_1 _res = {v___y_788_, v___y_789_};
return _res;
}
else
{
uint8_t v_tag_790_; 
lean_dec_ref(v_msg_769_);
v_tag_790_ = 1;
struct lean_results_1 _res = {v___y_773_, v_tag_790_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg___boxed(lean_object* v_ref_791_, lean_object* v_msg_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_res_796_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(v_ref_791_, v_msg_792_, v___y_793_, v___y_794_);
v_res_796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_796_, 0, _res.v0);
}
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v_ref_791_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(lean_object* v_x_797_, lean_object* v_x_798_){
_start:
{
if (!lean_is_scalar(v_x_798_))
{
lean_object* v_key_799_; lean_object* v_value_800_; lean_object* v_tail_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_824_; 
v_key_799_ = lean_ctor_get(v_x_798_, 0);
v_value_800_ = lean_ctor_get(v_x_798_, 1);
v_tail_801_ = lean_ctor_get(v_x_798_, 2);
v_isSharedCheck_824_ = !lean_is_exclusive(v_x_798_);
if (v_isSharedCheck_824_ == 0)
{
v___x_803_ = v_x_798_;
v_isShared_804_ = v_isSharedCheck_824_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_tail_801_);
lean_inc(v_value_800_);
lean_inc(v_key_799_);
lean_dec(v_x_798_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_824_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; uint64_t v___x_806_; uint64_t v___x_807_; uint64_t v___x_808_; uint64_t v_fold_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v___x_812_; size_t v___x_813_; size_t v___x_814_; size_t v___x_815_; size_t v___x_816_; size_t v___x_817_; lean_object* v___x_818_; lean_object* v___x_820_; 
v___x_805_ = lean_array_get_size(v_x_797_);
v___x_806_ = l_Lean_Syntax_instHashableRange_hash(v_key_799_);
v___x_807_ = 32ULL;
v___x_808_ = lean_uint64_shift_right(v___x_806_, v___x_807_);
v_fold_809_ = lean_uint64_xor(v___x_806_, v___x_808_);
v___x_810_ = 16ULL;
v___x_811_ = lean_uint64_shift_right(v_fold_809_, v___x_810_);
v___x_812_ = lean_uint64_xor(v_fold_809_, v___x_811_);
v___x_813_ = lean_uint64_to_usize(v___x_812_);
v___x_814_ = lean_usize_of_nat(v___x_805_);
v___x_815_ = ((size_t)1ULL);
v___x_816_ = lean_usize_sub(v___x_814_, v___x_815_);
v___x_817_ = lean_usize_land(v___x_813_, v___x_816_);
v___x_818_ = lean_array_uget_borrowed(v_x_797_, v___x_817_);
lean_inc(v___x_818_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 2, v___x_818_);
v___x_820_ = v___x_803_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_key_799_);
lean_ctor_set(v_reuseFailAlloc_823_, 1, v_value_800_);
lean_ctor_set(v_reuseFailAlloc_823_, 2, v___x_818_);
v___x_820_ = v_reuseFailAlloc_823_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
lean_object* v___x_821_; 
v___x_821_ = lean_array_uset(v_x_797_, v___x_817_, v___x_820_);
v_x_797_ = v___x_821_;
v_x_798_ = v_tail_801_;
goto _start;
}
}
}
else
{
return v_x_797_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(lean_object* v_i_825_, lean_object* v_source_826_, lean_object* v_target_827_){
_start:
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = lean_array_get_size(v_source_826_);
v___x_829_ = lean_nat_dec_lt(v_i_825_, v___x_828_);
if (v___x_829_ == 0)
{
lean_dec_ref(v_source_826_);
lean_dec(v_i_825_);
return v_target_827_;
}
else
{
lean_object* v_xs_830_; lean_object* v_es_831_; lean_object* v___x_832_; lean_object* v_source_833_; lean_object* v_target_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_xs_830_ = lean_ensure_exclusive_array(v_source_826_);
v_es_831_ = lean_array_fget_borrowed(v_xs_830_, v_i_825_);
v___x_832_ = lean_box(0);
v_source_833_ = lean_array_fset_exclusive_no_dec(v_xs_830_, v_i_825_, v___x_832_);
v_target_834_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(v_target_827_, v_es_831_);
v___x_835_ = lean_unsigned_to_nat(1u);
v___x_836_ = lean_nat_add(v_i_825_, v___x_835_);
lean_dec(v_i_825_);
v_i_825_ = v___x_836_;
v_source_826_ = v_source_833_;
v_target_827_ = v_target_834_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(lean_object* v_data_838_){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_nbuckets_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_839_ = lean_array_get_size(v_data_838_);
v___x_840_ = lean_unsigned_to_nat(2u);
v_nbuckets_841_ = lean_nat_mul(v___x_839_, v___x_840_);
v___x_842_ = lean_unsigned_to_nat(0u);
v___x_843_ = lean_box(0);
v___x_844_ = lean_mk_array(v_nbuckets_841_, v___x_843_);
v___x_845_ = lean_array_propagate_mark(v_data_838_, v___x_844_);
v___x_846_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(v___x_842_, v_data_838_, v___x_845_);
return v___x_846_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(lean_object* v_a_847_, lean_object* v_x_848_){
_start:
{
if (!lean_is_scalar(v_x_848_))
{
lean_object* v_key_850_; lean_object* v_tail_851_; uint8_t v___x_852_; 
v_key_850_ = lean_ctor_get(v_x_848_, 0);
v_tail_851_ = lean_ctor_get(v_x_848_, 2);
v___x_852_ = l_Lean_Syntax_instBEqRange_beq(v_key_850_, v_a_847_);
if (v___x_852_ == 0)
{
v_x_848_ = v_tail_851_;
goto _start;
}
else
{
return v___x_852_;
}
}
else
{
uint8_t v___x_849_; 
v___x_849_ = 0;
return v___x_849_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg___boxed(lean_object* v_a_854_, lean_object* v_x_855_){
_start:
{
uint8_t v_res_856_; lean_object* v_r_857_; 
v_res_856_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(v_a_854_, v_x_855_);
lean_dec(v_x_855_);
lean_dec_ref(v_a_854_);
v_r_857_ = lean_box(v_res_856_);
return v_r_857_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(lean_object* v_a_858_, lean_object* v_b_859_, lean_object* v_x_860_){
_start:
{
if (!lean_is_scalar(v_x_860_))
{
lean_object* v_key_861_; lean_object* v_value_862_; lean_object* v_tail_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_875_; 
v_key_861_ = lean_ctor_get(v_x_860_, 0);
v_value_862_ = lean_ctor_get(v_x_860_, 1);
v_tail_863_ = lean_ctor_get(v_x_860_, 2);
v_isSharedCheck_875_ = !lean_is_exclusive(v_x_860_);
if (v_isSharedCheck_875_ == 0)
{
v___x_865_ = v_x_860_;
v_isShared_866_ = v_isSharedCheck_875_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_tail_863_);
lean_inc(v_value_862_);
lean_inc(v_key_861_);
lean_dec(v_x_860_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_875_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
uint8_t v___x_867_; 
v___x_867_ = l_Lean_Syntax_instBEqRange_beq(v_key_861_, v_a_858_);
if (v___x_867_ == 0)
{
lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_868_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(v_a_858_, v_b_859_, v_tail_863_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 2, v___x_868_);
v___x_870_ = v___x_865_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v_key_861_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_value_862_);
lean_ctor_set(v_reuseFailAlloc_871_, 2, v___x_868_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
else
{
lean_object* v___x_873_; 
lean_dec(v_value_862_);
lean_dec(v_key_861_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 1, v_b_859_);
lean_ctor_set(v___x_865_, 0, v_a_858_);
v___x_873_ = v___x_865_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_a_858_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_b_859_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v_tail_863_);
v___x_873_ = v_reuseFailAlloc_874_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
return v___x_873_;
}
}
}
}
else
{
lean_dec(v_b_859_);
lean_dec_ref(v_a_858_);
return v_x_860_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(lean_object* v_m_876_, lean_object* v_a_877_, lean_object* v_b_878_){
_start:
{
lean_object* v_size_879_; lean_object* v_buckets_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_923_; 
v_size_879_ = lean_ctor_get(v_m_876_, 0);
v_buckets_880_ = lean_ctor_get(v_m_876_, 1);
v_isSharedCheck_923_ = !lean_is_exclusive(v_m_876_);
if (v_isSharedCheck_923_ == 0)
{
v___x_882_ = v_m_876_;
v_isShared_883_ = v_isSharedCheck_923_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_buckets_880_);
lean_inc(v_size_879_);
lean_dec(v_m_876_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_923_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_884_; uint64_t v___x_885_; uint64_t v___x_886_; uint64_t v___x_887_; uint64_t v_fold_888_; uint64_t v___x_889_; uint64_t v___x_890_; uint64_t v___x_891_; size_t v___x_892_; size_t v___x_893_; size_t v___x_894_; size_t v___x_895_; size_t v___x_896_; lean_object* v_bkt_897_; uint8_t v___x_898_; 
v___x_884_ = lean_array_get_size(v_buckets_880_);
v___x_885_ = l_Lean_Syntax_instHashableRange_hash(v_a_877_);
v___x_886_ = 32ULL;
v___x_887_ = lean_uint64_shift_right(v___x_885_, v___x_886_);
v_fold_888_ = lean_uint64_xor(v___x_885_, v___x_887_);
v___x_889_ = 16ULL;
v___x_890_ = lean_uint64_shift_right(v_fold_888_, v___x_889_);
v___x_891_ = lean_uint64_xor(v_fold_888_, v___x_890_);
v___x_892_ = lean_uint64_to_usize(v___x_891_);
v___x_893_ = lean_usize_of_nat(v___x_884_);
v___x_894_ = ((size_t)1ULL);
v___x_895_ = lean_usize_sub(v___x_893_, v___x_894_);
v___x_896_ = lean_usize_land(v___x_892_, v___x_895_);
v_bkt_897_ = lean_array_uget_borrowed(v_buckets_880_, v___x_896_);
v___x_898_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(v_a_877_, v_bkt_897_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; lean_object* v_size_x27_900_; lean_object* v___x_901_; lean_object* v_buckets_x27_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; uint8_t v___x_908_; 
v___x_899_ = lean_unsigned_to_nat(1u);
v_size_x27_900_ = lean_nat_add(v_size_879_, v___x_899_);
lean_dec(v_size_879_);
lean_inc(v_bkt_897_);
v___x_901_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_901_, 0, v_a_877_);
lean_ctor_set(v___x_901_, 1, v_b_878_);
lean_ctor_set(v___x_901_, 2, v_bkt_897_);
v_buckets_x27_902_ = lean_array_uset(v_buckets_880_, v___x_896_, v___x_901_);
v___x_903_ = lean_unsigned_to_nat(4u);
v___x_904_ = lean_nat_mul(v_size_x27_900_, v___x_903_);
v___x_905_ = lean_unsigned_to_nat(3u);
v___x_906_ = lean_nat_div(v___x_904_, v___x_905_);
lean_dec(v___x_904_);
v___x_907_ = lean_array_get_size(v_buckets_x27_902_);
v___x_908_ = lean_nat_dec_le(v___x_906_, v___x_907_);
lean_dec(v___x_906_);
if (v___x_908_ == 0)
{
lean_object* v_val_909_; lean_object* v___x_911_; 
v_val_909_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(v_buckets_x27_902_);
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v_val_909_);
lean_ctor_set(v___x_882_, 0, v_size_x27_900_);
v___x_911_ = v___x_882_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_size_x27_900_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_val_909_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
else
{
lean_object* v___x_914_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v_buckets_x27_902_);
lean_ctor_set(v___x_882_, 0, v_size_x27_900_);
v___x_914_ = v___x_882_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v_size_x27_900_);
lean_ctor_set(v_reuseFailAlloc_915_, 1, v_buckets_x27_902_);
v___x_914_ = v_reuseFailAlloc_915_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
return v___x_914_;
}
}
}
else
{
lean_object* v___x_916_; lean_object* v_buckets_x27_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_921_; 
lean_inc(v_bkt_897_);
v___x_916_ = lean_box(0);
v_buckets_x27_917_ = lean_array_uset(v_buckets_880_, v___x_896_, v___x_916_);
v___x_918_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(v_a_877_, v_b_878_, v_bkt_897_);
v___x_919_ = lean_array_uset(v_buckets_x27_917_, v___x_896_, v___x_918_);
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v___x_919_);
v___x_921_ = v___x_882_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_size_879_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v___x_919_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__1));
v___x_928_ = l_Lean_stringToMessageData(v___x_927_);
return v___x_928_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_930_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__3));
v___x_931_ = l_Lean_stringToMessageData(v___x_930_);
return v___x_931_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1(lean_object* v___x_944_, lean_object* v_val_945_, uint8_t v___x_946_, lean_object* v_ci_947_, lean_object* v_info_948_, lean_object* v_x_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
if (lean_ptr_tag(v_info_948_) == 10)
{
lean_object* v_i_953_; lean_object* v_stx_954_; lean_object* v_value_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_1041_; 
v_i_953_ = lean_ctor_get(v_info_948_, 0);
lean_inc_ref(v_i_953_);
v_stx_954_ = lean_ctor_get(v_i_953_, 0);
v_value_955_ = lean_ctor_get(v_i_953_, 1);
v_isSharedCheck_1041_ = !lean_is_exclusive(v_i_953_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_957_ = v_i_953_;
v_isShared_958_ = v_isSharedCheck_1041_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_value_955_);
lean_inc(v_stx_954_);
lean_dec(v_i_953_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_1041_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_959_; 
v___x_959_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_955_, v___x_944_);
lean_dec(v_value_955_);
if (lean_obj_tag(v___x_959_) == 1)
{
lean_object* v_val_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_1038_; 
v_val_960_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_962_ = v___x_959_;
v_isShared_963_ = v_isSharedCheck_1038_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_val_960_);
lean_dec(v___x_959_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_1038_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; 
v___x_964_ = l_Lean_Elab_Info_range_x3f(v_info_948_);
if (lean_obj_tag(v___x_964_) == 1)
{
lean_object* v_val_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_1035_; 
v_val_965_ = lean_ctor_get(v___x_964_, 0);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_967_ = v___x_964_;
v_isShared_968_ = v_isSharedCheck_1035_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_val_965_);
lean_dec(v___x_964_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_1035_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v_maskAcc_970_; lean_object* v___y_979_; lean_object* v___x_1029_; uint8_t v___x_1030_; 
v___x_1029_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__6));
lean_inc(v_stx_954_);
v___x_1030_ = l_Lean_Syntax_isOfKind(v_stx_954_, v___x_1029_);
if (v___x_1030_ == 0)
{
lean_object* v___x_1031_; uint8_t v___x_1032_; 
v___x_1031_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__8));
lean_inc(v_stx_954_);
v___x_1032_ = l_Lean_Syntax_isOfKind(v_stx_954_, v___x_1031_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; uint8_t v_tag_1034_; 
lean_del_object(v___x_967_);
lean_dec(v_val_965_);
lean_del_object(v___x_962_);
lean_dec(v_val_960_);
lean_del_object(v___x_957_);
lean_dec(v_stx_954_);
lean_dec_ref_known(v_info_948_, 1);
v___x_1033_ = lean_box(0);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
else
{
goto v___jp_983_;
}
}
else
{
goto v___jp_983_;
}
v___jp_969_:
{
lean_object* v___x_971_; lean_object* v___x_973_; 
v___x_971_ = lean_st_ref_take(v_val_945_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v_maskAcc_970_);
v___x_973_ = v___x_957_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_stx_954_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_maskAcc_970_);
v___x_973_ = v_reuseFailAlloc_977_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
lean_object* v___x_974_; lean_object* v___x_975_; uint8_t v_tag_976_; 
v___x_974_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(v___x_971_, v_val_965_, v___x_973_);
v___x_975_ = lean_st_ref_put(v_val_945_, v___x_974_);
v_tag_976_ = 0;
struct lean_results_1 _res = {v___x_975_, v_tag_976_};
return _res;
}
}
v___jp_978_:
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_980_ = lean_unsigned_to_nat(0u);
v___x_981_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__0));
v___x_982_ = l_Array_zipWithMAux___at___00Lean_Linter_unusedSimpArgs_spec__3(v___x_946_, v_val_960_, v___y_979_, v___x_980_, v___x_981_);
lean_dec_ref(v___y_979_);
lean_dec(v_val_960_);
v_maskAcc_970_ = v___x_982_;
goto v___jp_969_;
}
v___jp_983_:
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = lean_st_ref_get(v_val_945_);
v___x_985_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(v___x_984_, v_val_965_);
lean_dec(v___x_984_);
if (lean_obj_tag(v___x_985_) == 1)
{
lean_object* v_val_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_1028_; 
v_val_986_ = lean_ctor_get(v___x_985_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_988_ = v___x_985_;
v_isShared_989_ = v_isSharedCheck_1028_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_val_986_);
lean_dec(v___x_985_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_1028_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v_snd_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1026_; 
v_snd_990_ = lean_ctor_get(v_val_986_, 1);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_val_986_);
if (v_isSharedCheck_1026_ == 0)
{
lean_object* v_unused_1027_; 
v_unused_1027_ = lean_ctor_get(v_val_986_, 0);
lean_dec(v_unused_1027_);
v___x_992_ = v_val_986_;
v_isShared_993_ = v_isSharedCheck_1026_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_snd_990_);
lean_dec(v_val_986_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1026_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v___x_994_ = lean_array_get_size(v_val_960_);
v___x_995_ = lean_array_get_size(v_snd_990_);
v___x_996_ = lean_nat_dec_eq(v___x_994_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1024_; 
v___x_997_ = l_Lean_Elab_Info_stx(v_info_948_);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_info_948_);
if (v_isSharedCheck_1024_ == 0)
{
lean_object* v_unused_1025_; 
v_unused_1025_ = lean_ctor_get(v_info_948_, 0);
lean_dec(v_unused_1025_);
v___x_999_ = v_info_948_;
v_isShared_1000_ = v_isSharedCheck_1024_;
goto v_resetjp_998_;
}
else
{
lean_dec(v_info_948_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1024_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1004_; 
v___x_1001_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__2);
v___x_1002_ = l_Nat_reprFast(v___x_995_);
if (v_isShared_989_ == 0)
{
lean_ctor_set_tag(v___x_988_, 3);
lean_ctor_set(v___x_988_, 0, v___x_1002_);
v___x_1004_ = v___x_988_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1002_);
v___x_1004_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
lean_object* v___x_1006_; 
if (v_isShared_968_ == 0)
{
lean_ctor_set_tag(v___x_967_, 0);
lean_ctor_set(v___x_967_, 0, v___x_1004_);
v___x_1006_ = v___x_967_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
lean_object* v___x_1008_; 
if (v_isShared_993_ == 0)
{
lean_ctor_set_tag(v___x_992_, 8);
lean_ctor_set(v___x_992_, 1, v___x_1006_);
lean_ctor_set(v___x_992_, 0, v___x_1001_);
v___x_1008_ = v___x_992_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1001_);
lean_ctor_set(v_reuseFailAlloc_1021_, 1, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1009_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___closed__4);
v___x_1010_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1008_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
v___x_1011_ = l_Nat_reprFast(v___x_994_);
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 3);
lean_ctor_set(v___x_962_, 0, v___x_1011_);
v___x_1013_ = v___x_962_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1015_; 
if (v_isShared_1000_ == 0)
{
lean_ctor_set_tag(v___x_999_, 0);
lean_ctor_set(v___x_999_, 0, v___x_1013_);
v___x_1015_ = v___x_999_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v___x_1013_);
v___x_1015_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1016_; lean_object* v___y_1017_; uint8_t v___y_1018_; 
v___x_1016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1010_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(v___x_997_, v___x_1016_, v___y_950_, v___y_951_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
lean_dec(v___x_997_);
if (v___y_1018_ == 0)
{
lean_dec(v___y_1017_);
v___y_979_ = v_snd_990_;
goto v___jp_978_;
}
else
{
lean_dec(v_snd_990_);
lean_dec(v_val_965_);
lean_dec(v_val_960_);
lean_del_object(v___x_957_);
lean_dec(v_stx_954_);
struct lean_results_1 _res = {v___y_1017_, v___y_1018_};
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
lean_del_object(v___x_992_);
lean_del_object(v___x_988_);
lean_del_object(v___x_967_);
lean_del_object(v___x_962_);
lean_dec_ref_known(v_info_948_, 1);
v___y_979_ = v_snd_990_;
goto v___jp_978_;
}
}
}
}
else
{
lean_dec(v___x_985_);
lean_del_object(v___x_967_);
lean_del_object(v___x_962_);
lean_dec_ref_known(v_info_948_, 1);
v_maskAcc_970_ = v_val_960_;
goto v___jp_969_;
}
}
}
}
else
{
lean_object* v___x_1036_; uint8_t v_tag_1037_; 
lean_dec(v___x_964_);
lean_del_object(v___x_962_);
lean_dec(v_val_960_);
lean_del_object(v___x_957_);
lean_dec(v_stx_954_);
lean_dec_ref_known(v_info_948_, 1);
v___x_1036_ = lean_box(0);
v_tag_1037_ = 0;
struct lean_results_1 _res = {v___x_1036_, v_tag_1037_};
return _res;
}
}
}
else
{
lean_object* v___x_1039_; uint8_t v_tag_1040_; 
lean_dec(v___x_959_);
lean_del_object(v___x_957_);
lean_dec(v_stx_954_);
lean_dec_ref_known(v_info_948_, 1);
v___x_1039_ = lean_box(0);
v_tag_1040_ = 0;
struct lean_results_1 _res = {v___x_1039_, v_tag_1040_};
return _res;
}
}
}
else
{
lean_object* v___x_1042_; uint8_t v_tag_1043_; 
lean_dec_ref(v_info_948_);
v___x_1042_ = lean_box(0);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1042_, v_tag_1043_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___boxed(lean_object* v___x_1044_, lean_object* v_val_1045_, lean_object* v___x_1046_, lean_object* v_ci_1047_, lean_object* v_info_1048_, lean_object* v_x_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
uint8_t v___x_12377__boxed_1053_; lean_object* v_res_1054_; 
v___x_12377__boxed_1053_ = lean_unbox(v___x_1046_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1(v___x_1044_, v_val_1045_, v___x_12377__boxed_1053_, v_ci_1047_, v_info_1048_, v_x_1049_, v___y_1050_, v___y_1051_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
lean_dec_ref(v_x_1049_);
lean_dec_ref(v_ci_1047_);
lean_dec(v_val_1045_);
lean_dec(v___x_1044_);
return v_res_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0(uint8_t v___x_1055_, lean_object* v_x_1056_, lean_object* v_x_1057_, lean_object* v_x_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
uint8_t v_tag_1062_; lean_object* v___x_1063_; 
v_tag_1062_ = 0;
v___x_1063_ = lean_box(v___x_1055_);
struct lean_results_1 _res = {v___x_1063_, v_tag_1062_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0___boxed(lean_object* v___x_1064_, lean_object* v_x_1065_, lean_object* v_x_1066_, lean_object* v_x_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
uint8_t v___x_12594__boxed_1071_; lean_object* v_res_1072_; 
v___x_12594__boxed_1071_ = lean_unbox(v___x_1064_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0(v___x_12594__boxed_1071_, v_x_1065_, v_x_1066_, v_x_1067_, v___y_1068_, v___y_1069_);
v_res_1072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1072_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec_ref(v_x_1067_);
lean_dec_ref(v_x_1066_);
lean_dec_ref(v_x_1065_);
return v_res_1072_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0(void){
_start:
{
lean_object* v___x_1073_; 
v___x_1073_ = l_instMonadEIO___redArg();
return v___x_1073_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(lean_object* v_msg_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v_toApplicative_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1113_; 
v___x_1080_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__0);
v___x_1081_ = l_StateRefT_x27_instMonad___redArg(v___x_1080_);
v_toApplicative_1082_ = lean_ctor_get(v___x_1081_, 0);
v_isSharedCheck_1113_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1113_ == 0)
{
lean_object* v_unused_1114_; 
v_unused_1114_ = lean_ctor_get(v___x_1081_, 1);
lean_dec(v_unused_1114_);
v___x_1084_ = v___x_1081_;
v_isShared_1085_ = v_isSharedCheck_1113_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_toApplicative_1082_);
lean_dec(v___x_1081_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1113_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v_toFunctor_1086_; lean_object* v_toSeq_1087_; lean_object* v_toSeqLeft_1088_; lean_object* v_toSeqRight_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1111_; 
v_toFunctor_1086_ = lean_ctor_get(v_toApplicative_1082_, 0);
v_toSeq_1087_ = lean_ctor_get(v_toApplicative_1082_, 2);
v_toSeqLeft_1088_ = lean_ctor_get(v_toApplicative_1082_, 3);
v_toSeqRight_1089_ = lean_ctor_get(v_toApplicative_1082_, 4);
v_isSharedCheck_1111_ = !lean_is_exclusive(v_toApplicative_1082_);
if (v_isSharedCheck_1111_ == 0)
{
lean_object* v_unused_1112_; 
v_unused_1112_ = lean_ctor_get(v_toApplicative_1082_, 1);
lean_dec(v_unused_1112_);
v___x_1091_ = v_toApplicative_1082_;
v_isShared_1092_ = v_isSharedCheck_1111_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_toSeqRight_1089_);
lean_inc(v_toSeqLeft_1088_);
lean_inc(v_toSeq_1087_);
lean_inc(v_toFunctor_1086_);
lean_dec(v_toApplicative_1082_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1111_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___f_1093_; lean_object* v___f_1094_; lean_object* v___f_1095_; lean_object* v___f_1096_; lean_object* v___x_1097_; lean_object* v___f_1098_; lean_object* v___f_1099_; lean_object* v___f_1100_; lean_object* v___x_1102_; 
v___f_1093_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__1));
v___f_1094_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___closed__2));
lean_inc_ref(v_toFunctor_1086_);
v___f_1095_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1095_, 0, v_toFunctor_1086_);
v___f_1096_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1096_, 0, v_toFunctor_1086_);
v___x_1097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1097_, 0, v___f_1095_);
lean_ctor_set(v___x_1097_, 1, v___f_1096_);
v___f_1098_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1098_, 0, v_toSeqRight_1089_);
v___f_1099_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1099_, 0, v_toSeqLeft_1088_);
v___f_1100_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1100_, 0, v_toSeq_1087_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 4, v___f_1098_);
lean_ctor_set(v___x_1091_, 3, v___f_1099_);
lean_ctor_set(v___x_1091_, 2, v___f_1100_);
lean_ctor_set(v___x_1091_, 1, v___f_1093_);
lean_ctor_set(v___x_1091_, 0, v___x_1097_);
v___x_1102_ = v___x_1091_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1097_);
lean_ctor_set(v_reuseFailAlloc_1110_, 1, v___f_1093_);
lean_ctor_set(v_reuseFailAlloc_1110_, 2, v___f_1100_);
lean_ctor_set(v_reuseFailAlloc_1110_, 3, v___f_1099_);
lean_ctor_set(v_reuseFailAlloc_1110_, 4, v___f_1098_);
v___x_1102_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
lean_object* v___x_1104_; 
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 1, v___f_1094_);
lean_ctor_set(v___x_1084_, 0, v___x_1102_);
v___x_1104_ = v___x_1084_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v___x_1102_);
lean_ctor_set(v_reuseFailAlloc_1109_, 1, v___f_1094_);
v___x_1104_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_9133__overap_1107_; lean_object* v___x_1108_; 
v___x_1105_ = lean_box(0);
v___x_1106_ = l_instInhabitedOfMonad___redArg(v___x_1104_, v___x_1105_);
v___x_9133__overap_1107_ = lean_panic_fn_borrowed(v___x_1106_, v_msg_1076_);
lean_dec(v___x_1106_);
lean_inc(v___y_1078_);
lean_inc_ref(v___y_1077_);
v___x_1108_ = lean_apply_3(v___x_9133__overap_1107_, v___y_1077_, v___y_1078_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1108_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1108_);
lean_dec_ref(v___x_1108_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11___boxed(lean_object* v_msg_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(v_msg_1115_, v___y_1116_, v___y_1117_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
return v_res_1119_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1123_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__2));
v___x_1124_ = lean_unsigned_to_nat(23u);
v___x_1125_ = lean_unsigned_to_nat(81u);
v___x_1126_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__1));
v___x_1127_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__0));
v___x_1128_ = l_mkPanicMessageWithDecl(v___x_1127_, v___x_1126_, v___x_1125_, v___x_1124_, v___x_1123_);
return v___x_1128_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0(void){
_start:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(lean_object* v_preNode_1130_, lean_object* v_postNode_1131_, lean_object* v___x_1132_, lean_object* v_x_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
if (lean_ptr_tag(v_x_1133_) == 0)
{
lean_object* v_cs_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v_cs_1137_ = lean_ctor_get(v_x_1133_, 0);
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_array_get_size(v_cs_1137_);
v___x_1140_ = lean_box(0);
v___x_1141_ = lean_nat_dec_lt(v___x_1138_, v___x_1139_);
if (v___x_1141_ == 0)
{
uint8_t v_tag_1142_; 
lean_dec(v___x_1132_);
lean_dec_ref(v_postNode_1131_);
lean_dec_ref(v_preNode_1130_);
v_tag_1142_ = 0;
struct lean_results_1 _res = {v___x_1140_, v_tag_1142_};
return _res;
}
else
{
size_t v___x_1143_; size_t v___x_1144_; 
v___x_1143_ = ((size_t)0ULL);
v___x_1144_ = lean_usize_of_nat(v___x_1139_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(v_preNode_1130_, v_postNode_1131_, v___x_1132_, v_cs_1137_, v___x_1143_, v___x_1144_, v___x_1140_, v___y_1134_, v___y_1135_);
}
}
else
{
lean_object* v_vs_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v_vs_1147_ = lean_ctor_get(v_x_1133_, 0);
v___x_1148_ = lean_unsigned_to_nat(0u);
v___x_1149_ = lean_array_get_size(v_vs_1147_);
v___x_1150_ = lean_box(0);
v___x_1151_ = lean_nat_dec_lt(v___x_1148_, v___x_1149_);
if (v___x_1151_ == 0)
{
uint8_t v_tag_1152_; 
lean_dec(v___x_1132_);
lean_dec_ref(v_postNode_1131_);
lean_dec_ref(v_preNode_1130_);
v_tag_1152_ = 0;
struct lean_results_1 _res = {v___x_1150_, v_tag_1152_};
return _res;
}
else
{
size_t v___x_1153_; size_t v___x_1154_; 
v___x_1153_ = ((size_t)0ULL);
v___x_1154_ = lean_usize_of_nat(v___x_1149_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1130_, v_postNode_1131_, v___x_1132_, v_vs_1147_, v___x_1153_, v___x_1154_, v___x_1150_, v___y_1134_, v___y_1135_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(lean_object* v_preNode_1157_, lean_object* v_postNode_1158_, lean_object* v___x_1159_, lean_object* v_as_1160_, size_t v_i_1161_, size_t v_stop_1162_, lean_object* v_b_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
uint8_t v___x_1167_; 
v___x_1167_ = lean_usize_dec_eq(v_i_1161_, v_stop_1162_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1168_; lean_object* v___y_1169_; uint8_t v___y_1170_; 
v___x_1168_ = lean_array_uget_borrowed(v_as_1160_, v_i_1161_);
lean_inc(v___x_1159_);
lean_inc_ref(v_postNode_1158_);
lean_inc_ref(v_preNode_1157_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(v_preNode_1157_, v_postNode_1158_, v___x_1159_, v___x_1168_, v___y_1164_, v___y_1165_);
v___y_1169_ = _res.v0;
v___y_1170_ = _res.v1;
}
if (v___y_1170_ == 0)
{
size_t v___x_1171_; size_t v___x_1172_; 
v___x_1171_ = ((size_t)1ULL);
v___x_1172_ = lean_usize_add(v_i_1161_, v___x_1171_);
v_i_1161_ = v___x_1172_;
v_b_1163_ = v___y_1169_;
goto _start;
}
else
{
lean_dec(v___x_1159_);
lean_dec_ref(v_postNode_1158_);
lean_dec_ref(v_preNode_1157_);
struct lean_results_1 _res = {v___y_1169_, v___y_1170_};
return _res;
}
}
else
{
uint8_t v_tag_1175_; 
lean_dec(v___x_1159_);
lean_dec_ref(v_postNode_1158_);
lean_dec_ref(v_preNode_1157_);
v_tag_1175_ = 0;
struct lean_results_1 _res = {v_b_1163_, v_tag_1175_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(lean_object* v_preNode_1176_, lean_object* v_postNode_1177_, lean_object* v___x_1178_, lean_object* v_x_1179_, size_t v_x_1180_, size_t v_x_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
if (lean_ptr_tag(v_x_1179_) == 0)
{
lean_object* v_cs_1185_; lean_object* v___x_1186_; size_t v___x_1187_; lean_object* v_j_1188_; lean_object* v___x_1189_; size_t v___x_1190_; size_t v___x_1191_; size_t v___x_1192_; size_t v___x_1193_; size_t v___x_1194_; size_t v___x_1195_; lean_object* v___y_1196_; uint8_t v___y_1197_; 
v_cs_1185_ = lean_ctor_get(v_x_1179_, 0);
v___x_1186_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___closed__0);
v___x_1187_ = lean_usize_shift_right(v_x_1180_, v_x_1181_);
v_j_1188_ = lean_usize_to_nat(v___x_1187_);
v___x_1189_ = lean_array_get_borrowed(v___x_1186_, v_cs_1185_, v_j_1188_);
v___x_1190_ = ((size_t)1ULL);
v___x_1191_ = lean_usize_shift_left(v___x_1190_, v_x_1181_);
v___x_1192_ = lean_usize_sub(v___x_1191_, v___x_1190_);
v___x_1193_ = lean_usize_land(v_x_1180_, v___x_1192_);
v___x_1194_ = ((size_t)5ULL);
v___x_1195_ = lean_usize_sub(v_x_1181_, v___x_1194_);
lean_inc(v___x_1178_);
lean_inc_ref(v_postNode_1177_);
lean_inc_ref(v_preNode_1176_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(v_preNode_1176_, v_postNode_1177_, v___x_1178_, v___x_1189_, v___x_1193_, v___x_1195_, v___y_1182_, v___y_1183_);
v___y_1196_ = _res.v0;
v___y_1197_ = _res.v1;
}
if (v___y_1197_ == 0)
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; 
lean_dec(v___y_1196_);
v___x_1198_ = lean_unsigned_to_nat(1u);
v___x_1199_ = lean_nat_add(v_j_1188_, v___x_1198_);
lean_dec(v_j_1188_);
v___x_1200_ = lean_array_get_size(v_cs_1185_);
v___x_1201_ = lean_box(0);
v___x_1202_ = lean_nat_dec_lt(v___x_1199_, v___x_1200_);
if (v___x_1202_ == 0)
{
uint8_t v_tag_1203_; 
lean_dec(v___x_1199_);
lean_dec(v___x_1178_);
lean_dec_ref(v_postNode_1177_);
lean_dec_ref(v_preNode_1176_);
v_tag_1203_ = 0;
struct lean_results_1 _res = {v___x_1201_, v_tag_1203_};
return _res;
}
else
{
size_t v___x_1204_; size_t v___x_1205_; 
v___x_1204_ = lean_usize_of_nat(v___x_1199_);
lean_dec(v___x_1199_);
v___x_1205_ = lean_usize_of_nat(v___x_1200_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(v_preNode_1176_, v_postNode_1177_, v___x_1178_, v_cs_1185_, v___x_1204_, v___x_1205_, v___x_1201_, v___y_1182_, v___y_1183_);
}
}
else
{
lean_dec(v_j_1188_);
lean_dec(v___x_1178_);
lean_dec_ref(v_postNode_1177_);
lean_dec_ref(v_preNode_1176_);
struct lean_results_1 _res = {v___y_1196_, v___y_1197_};
return _res;
}
}
else
{
lean_object* v_vs_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; uint8_t v___x_1212_; 
v_vs_1208_ = lean_ctor_get(v_x_1179_, 0);
v___x_1209_ = lean_usize_to_nat(v_x_1180_);
v___x_1210_ = lean_array_get_size(v_vs_1208_);
v___x_1211_ = lean_box(0);
v___x_1212_ = lean_nat_dec_lt(v___x_1209_, v___x_1210_);
if (v___x_1212_ == 0)
{
uint8_t v_tag_1213_; 
lean_dec(v___x_1209_);
lean_dec(v___x_1178_);
lean_dec_ref(v_postNode_1177_);
lean_dec_ref(v_preNode_1176_);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v___x_1211_, v_tag_1213_};
return _res;
}
else
{
size_t v___x_1214_; size_t v___x_1215_; 
v___x_1214_ = lean_usize_of_nat(v___x_1209_);
lean_dec(v___x_1209_);
v___x_1215_ = lean_usize_of_nat(v___x_1210_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1176_, v_postNode_1177_, v___x_1178_, v_vs_1208_, v___x_1214_, v___x_1215_, v___x_1211_, v___y_1182_, v___y_1183_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(lean_object* v_preNode_1218_, lean_object* v_postNode_1219_, lean_object* v___x_1220_, lean_object* v_t_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v_root_1225_; lean_object* v_tail_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; 
v_root_1225_ = lean_ctor_get(v_t_1221_, 0);
v_tail_1226_ = lean_ctor_get(v_t_1221_, 1);
lean_inc(v___x_1220_);
lean_inc_ref(v_postNode_1219_);
lean_inc_ref(v_preNode_1218_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(v_preNode_1218_, v_postNode_1219_, v___x_1220_, v_root_1225_, v___y_1222_, v___y_1223_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
if (v___y_1228_ == 0)
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
lean_dec(v___y_1227_);
v___x_1229_ = lean_unsigned_to_nat(0u);
v___x_1230_ = lean_array_get_size(v_tail_1226_);
v___x_1231_ = lean_box(0);
v___x_1232_ = lean_nat_dec_lt(v___x_1229_, v___x_1230_);
if (v___x_1232_ == 0)
{
uint8_t v_tag_1233_; 
lean_dec(v___x_1220_);
lean_dec_ref(v_postNode_1219_);
lean_dec_ref(v_preNode_1218_);
v_tag_1233_ = 0;
struct lean_results_1 _res = {v___x_1231_, v_tag_1233_};
return _res;
}
else
{
size_t v___x_1234_; size_t v___x_1235_; 
v___x_1234_ = ((size_t)0ULL);
v___x_1235_ = lean_usize_of_nat(v___x_1230_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1218_, v_postNode_1219_, v___x_1220_, v_tail_1226_, v___x_1234_, v___x_1235_, v___x_1231_, v___y_1222_, v___y_1223_);
}
}
else
{
lean_dec(v___x_1220_);
lean_dec_ref(v_postNode_1219_);
lean_dec_ref(v_preNode_1218_);
struct lean_results_1 _res = {v___y_1227_, v___y_1228_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(lean_object* v_preNode_1238_, lean_object* v_postNode_1239_, lean_object* v___x_1240_, lean_object* v_t_1241_, lean_object* v_start_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v___x_1246_; uint8_t v___x_1247_; 
v___x_1246_ = lean_unsigned_to_nat(0u);
v___x_1247_ = lean_nat_dec_eq(v_start_1242_, v___x_1246_);
if (v___x_1247_ == 0)
{
lean_object* v_root_1248_; lean_object* v_tail_1249_; size_t v_shift_1250_; lean_object* v_tailOff_1251_; uint8_t v___x_1252_; 
v_root_1248_ = lean_ctor_get(v_t_1241_, 0);
v_tail_1249_ = lean_ctor_get(v_t_1241_, 1);
v_shift_1250_ = lean_ctor_get_usize(v_t_1241_, 4);
v_tailOff_1251_ = lean_ctor_get(v_t_1241_, 3);
v___x_1252_ = lean_nat_dec_le(v_tailOff_1251_, v_start_1242_);
if (v___x_1252_ == 0)
{
size_t v___x_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v___x_1253_ = lean_usize_of_nat(v_start_1242_);
lean_inc(v___x_1240_);
lean_inc_ref(v_postNode_1239_);
lean_inc_ref(v_preNode_1238_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(v_preNode_1238_, v_postNode_1239_, v___x_1240_, v_root_1248_, v___x_1253_, v_shift_1250_, v___y_1243_, v___y_1244_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
lean_object* v___x_1256_; lean_object* v___x_1257_; uint8_t v___x_1258_; 
lean_dec(v___y_1254_);
v___x_1256_ = lean_array_get_size(v_tail_1249_);
v___x_1257_ = lean_box(0);
v___x_1258_ = lean_nat_dec_lt(v___x_1246_, v___x_1256_);
if (v___x_1258_ == 0)
{
uint8_t v_tag_1259_; 
lean_dec(v___x_1240_);
lean_dec_ref(v_postNode_1239_);
lean_dec_ref(v_preNode_1238_);
v_tag_1259_ = 0;
struct lean_results_1 _res = {v___x_1257_, v_tag_1259_};
return _res;
}
else
{
size_t v___x_1260_; size_t v___x_1261_; 
v___x_1260_ = ((size_t)0ULL);
v___x_1261_ = lean_usize_of_nat(v___x_1256_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1238_, v_postNode_1239_, v___x_1240_, v_tail_1249_, v___x_1260_, v___x_1261_, v___x_1257_, v___y_1243_, v___y_1244_);
}
}
else
{
lean_dec(v___x_1240_);
lean_dec_ref(v_postNode_1239_);
lean_dec_ref(v_preNode_1238_);
struct lean_results_1 _res = {v___y_1254_, v___y_1255_};
return _res;
}
}
else
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; uint8_t v___x_1267_; 
v___x_1264_ = lean_nat_sub(v_start_1242_, v_tailOff_1251_);
v___x_1265_ = lean_array_get_size(v_tail_1249_);
v___x_1266_ = lean_box(0);
v___x_1267_ = lean_nat_dec_lt(v___x_1264_, v___x_1265_);
if (v___x_1267_ == 0)
{
uint8_t v_tag_1268_; 
lean_dec(v___x_1264_);
lean_dec(v___x_1240_);
lean_dec_ref(v_postNode_1239_);
lean_dec_ref(v_preNode_1238_);
v_tag_1268_ = 0;
struct lean_results_1 _res = {v___x_1266_, v_tag_1268_};
return _res;
}
else
{
size_t v___x_1269_; size_t v___x_1270_; 
v___x_1269_ = lean_usize_of_nat(v___x_1264_);
lean_dec(v___x_1264_);
v___x_1270_ = lean_usize_of_nat(v___x_1265_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1238_, v_postNode_1239_, v___x_1240_, v_tail_1249_, v___x_1269_, v___x_1270_, v___x_1266_, v___y_1243_, v___y_1244_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(v_preNode_1238_, v_postNode_1239_, v___x_1240_, v_t_1241_, v___y_1243_, v___y_1244_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(lean_object* v_preNode_1275_, lean_object* v_postNode_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
switch(lean_ptr_tag(v_a_1278_))
{
case 0:
{
lean_object* v_i_1282_; lean_object* v_t_1283_; lean_object* v___x_1284_; 
v_i_1282_ = lean_ctor_get(v_a_1278_, 0);
lean_inc_ref(v_i_1282_);
v_t_1283_ = lean_ctor_get(v_a_1278_, 1);
lean_inc_ref(v_t_1283_);
lean_dec_ref_known(v_a_1278_, 2);
v___x_1284_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1282_, v_a_1277_);
v_a_1277_ = v___x_1284_;
v_a_1278_ = v_t_1283_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_1277_))
{
lean_object* v_i_1290_; lean_object* v_children_1291_; lean_object* v_val_1292_; lean_object* v___x_1293_; 
v_i_1290_ = lean_ctor_get(v_a_1278_, 0);
lean_inc_ref_n(v_i_1290_, 2);
v_children_1291_ = lean_ctor_get(v_a_1278_, 1);
lean_inc_ref_n(v_children_1291_, 2);
lean_dec_ref_known(v_a_1278_, 2);
v_val_1292_ = lean_ctor_get(v_a_1277_, 0);
lean_inc_n(v_val_1292_, 2);
lean_inc_ref(v_preNode_1275_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
v___x_1293_ = lean_apply_6(v_preNode_1275_, v_val_1292_, v_i_1290_, v_children_1291_, v___y_1279_, v___y_1280_, lean_box(0));
if (lean_ptr_tag(v___x_1293_) == 0)
{
lean_object* v_a_1294_; uint8_t v___x_1295_; 
v_a_1294_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_a_1294_);
lean_dec_ref_known(v___x_1293_, 1);
v___x_1295_ = lean_unbox(v_a_1294_);
lean_dec(v_a_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; 
lean_dec_ref_known(v_a_1277_, 1);
lean_dec_ref(v_preNode_1275_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
v___x_1296_ = lean_apply_6(v_postNode_1276_, v_val_1292_, v_i_1290_, v_children_1291_, v___y_1279_, v___y_1280_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1296_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1296_);
lean_dec_ref(v___x_1296_);
return _res;
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v___x_1297_ = l_Lean_Elab_Info_updateContext_x3f(v_a_1277_, v_i_1290_);
v___x_1298_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_1276_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(v_preNode_1275_, v_postNode_1276_, v___x_1297_, v_children_1291_, v___x_1298_, v___y_1279_, v___y_1280_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
lean_object* v___x_1301_; 
lean_dec(v___y_1299_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
v___x_1301_ = lean_apply_6(v_postNode_1276_, v_val_1292_, v_i_1290_, v_children_1291_, v___y_1279_, v___y_1280_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1301_);
lean_dec_ref(v___x_1301_);
return _res;
}
else
{
lean_dec(v_val_1292_);
lean_dec_ref(v_children_1291_);
lean_dec_ref(v_i_1290_);
lean_dec_ref(v_postNode_1276_);
struct lean_results_1 _res = {v___y_1299_, v___y_1300_};
return _res;
}
}
}
else
{
lean_object* v_a_1302_; uint8_t v_tag_1303_; 
lean_dec(v_val_1292_);
lean_dec_ref(v_children_1291_);
lean_dec_ref_known(v_a_1277_, 1);
lean_dec_ref(v_i_1290_);
lean_dec_ref(v_postNode_1276_);
lean_dec_ref(v_preNode_1275_);
v_a_1302_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1293_, 1);
v_tag_1303_ = 1;
struct lean_results_1 _res = {v_a_1302_, v_tag_1303_};
return _res;
}
}
else
{
lean_object* v___x_1287_; 
lean_dec_ref_known(v_a_1278_, 2);
lean_dec_ref(v_postNode_1276_);
lean_dec_ref(v_preNode_1275_);
v___x_1287_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___closed__3);
return l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__11(v___x_1287_, v___y_1279_, v___y_1280_);
}
}
case 2:
{
lean_object* v___x_1304_; uint8_t v_tag_1305_; 
lean_dec_ref_known(v_a_1278_, 1);
lean_dec(v_a_1277_);
lean_dec_ref(v_postNode_1276_);
lean_dec_ref(v_preNode_1275_);
v___x_1304_ = lean_box(0);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v___x_1304_, v_tag_1305_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(lean_object* v_preNode_1306_, lean_object* v_postNode_1307_, lean_object* v___x_1308_, lean_object* v_as_1309_, size_t v_i_1310_, size_t v_stop_1311_, lean_object* v_b_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
uint8_t v___x_1316_; 
v___x_1316_ = lean_usize_dec_eq(v_i_1310_, v_stop_1311_);
if (v___x_1316_ == 0)
{
lean_object* v___x_1317_; lean_object* v___y_1318_; uint8_t v___y_1319_; 
v___x_1317_ = lean_array_uget_borrowed(v_as_1309_, v_i_1310_);
lean_inc(v___x_1317_);
lean_inc(v___x_1308_);
lean_inc_ref(v_postNode_1307_);
lean_inc_ref(v_preNode_1306_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(v_preNode_1306_, v_postNode_1307_, v___x_1308_, v___x_1317_, v___y_1313_, v___y_1314_);
v___y_1318_ = _res.v0;
v___y_1319_ = _res.v1;
}
if (v___y_1319_ == 0)
{
size_t v___x_1320_; size_t v___x_1321_; 
v___x_1320_ = ((size_t)1ULL);
v___x_1321_ = lean_usize_add(v_i_1310_, v___x_1320_);
v_i_1310_ = v___x_1321_;
v_b_1312_ = v___y_1318_;
goto _start;
}
else
{
lean_dec(v___x_1308_);
lean_dec_ref(v_postNode_1307_);
lean_dec_ref(v_preNode_1306_);
struct lean_results_1 _res = {v___y_1318_, v___y_1319_};
return _res;
}
}
else
{
uint8_t v_tag_1324_; 
lean_dec(v___x_1308_);
lean_dec_ref(v_postNode_1307_);
lean_dec_ref(v_preNode_1306_);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v_b_1312_, v_tag_1324_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17___boxed(lean_object* v_preNode_1325_, lean_object* v_postNode_1326_, lean_object* v___x_1327_, lean_object* v_as_1328_, lean_object* v_i_1329_, lean_object* v_stop_1330_, lean_object* v_b_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_){
_start:
{
size_t v_i_boxed_1335_; size_t v_stop_boxed_1336_; lean_object* v_res_1337_; 
v_i_boxed_1335_ = lean_unbox_usize(v_i_1329_);
lean_dec(v_i_1329_);
v_stop_boxed_1336_ = lean_unbox_usize(v_stop_1330_);
lean_dec(v_stop_1330_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__17(v_preNode_1325_, v_postNode_1326_, v___x_1327_, v_as_1328_, v_i_boxed_1335_, v_stop_boxed_1336_, v_b_1331_, v___y_1332_, v___y_1333_);
v_res_1337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1337_, 0, _res.v0);
}
lean_dec(v___y_1333_);
lean_dec_ref(v___y_1332_);
lean_dec_ref(v_as_1328_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26___boxed(lean_object* v_preNode_1338_, lean_object* v_postNode_1339_, lean_object* v___x_1340_, lean_object* v_as_1341_, lean_object* v_i_1342_, lean_object* v_stop_1343_, lean_object* v_b_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
size_t v_i_boxed_1348_; size_t v_stop_boxed_1349_; lean_object* v_res_1350_; 
v_i_boxed_1348_ = lean_unbox_usize(v_i_1342_);
lean_dec(v_i_1342_);
v_stop_boxed_1349_ = lean_unbox_usize(v_stop_1343_);
lean_dec(v_stop_1343_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__26(v_preNode_1338_, v_postNode_1339_, v___x_1340_, v_as_1341_, v_i_boxed_1348_, v_stop_boxed_1349_, v_b_1344_, v___y_1345_, v___y_1346_);
v_res_1350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1350_, 0, _res.v0);
}
lean_dec(v___y_1346_);
lean_dec_ref(v___y_1345_);
lean_dec_ref(v_as_1341_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18___boxed(lean_object* v_preNode_1351_, lean_object* v_postNode_1352_, lean_object* v___x_1353_, lean_object* v_t_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_res_1358_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__18(v_preNode_1351_, v_postNode_1352_, v___x_1353_, v_t_1354_, v___y_1355_, v___y_1356_);
v_res_1358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1358_, 0, _res.v0);
}
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec_ref(v_t_1354_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25___boxed(lean_object* v_preNode_1359_, lean_object* v_postNode_1360_, lean_object* v___x_1361_, lean_object* v_x_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16_spec__25(v_preNode_1359_, v_postNode_1360_, v___x_1361_, v_x_1362_, v___y_1363_, v___y_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec_ref(v_x_1362_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5___boxed(lean_object* v_preNode_1367_, lean_object* v_postNode_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(v_preNode_1367_, v_postNode_1368_, v_a_1369_, v_a_1370_, v___y_1371_, v___y_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
return v_res_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12___boxed(lean_object* v_preNode_1375_, lean_object* v_postNode_1376_, lean_object* v___x_1377_, lean_object* v_t_1378_, lean_object* v_start_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_res_1383_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12(v_preNode_1375_, v_postNode_1376_, v___x_1377_, v_t_1378_, v_start_1379_, v___y_1380_, v___y_1381_);
v_res_1383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1383_, 0, _res.v0);
}
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v_start_1379_);
lean_dec_ref(v_t_1378_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16___boxed(lean_object* v_preNode_1384_, lean_object* v_postNode_1385_, lean_object* v___x_1386_, lean_object* v_x_1387_, lean_object* v_x_1388_, lean_object* v_x_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
size_t v_x_12888__boxed_1393_; size_t v_x_12889__boxed_1394_; lean_object* v_res_1395_; 
v_x_12888__boxed_1393_ = lean_unbox_usize(v_x_1388_);
lean_dec(v_x_1388_);
v_x_12889__boxed_1394_ = lean_unbox_usize(v_x_1389_);
lean_dec(v_x_1389_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5_spec__12_spec__16(v_preNode_1384_, v_postNode_1385_, v___x_1386_, v_x_1387_, v_x_12888__boxed_1393_, v_x_12889__boxed_1394_, v___y_1390_, v___y_1391_);
v_res_1395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1395_, 0, _res.v0);
}
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec_ref(v_x_1387_);
return v_res_1395_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(uint8_t v___x_1396_, lean_object* v_val_1397_, lean_object* v_as_1398_, size_t v_sz_1399_, size_t v_i_1400_, lean_object* v_b_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
uint8_t v___x_1405_; 
v___x_1405_ = lean_usize_dec_lt(v_i_1400_, v_sz_1399_);
if (v___x_1405_ == 0)
{
uint8_t v_tag_1406_; 
lean_dec(v_val_1397_);
v_tag_1406_ = 0;
struct lean_results_1 _res = {v_b_1401_, v_tag_1406_};
return _res;
}
else
{
lean_object* v___x_1407_; lean_object* v___f_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___f_1411_; lean_object* v___x_1412_; lean_object* v_a_1413_; lean_object* v___x_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; 
v___x_1407_ = lean_box(v___x_1396_);
v___f_1408_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1408_, 0, v___x_1407_);
v___x_1409_ = l_Lean_Elab_Tactic_instImpl_00___x40_Lean_Elab_Tactic_Simp_2597418670____hygCtx___hyg_9_;
v___x_1410_ = lean_box(v___x_1396_);
lean_inc(v_val_1397_);
v___f_1411_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___lam__1___boxed), 9, 3);
lean_closure_set(v___f_1411_, 0, v___x_1409_);
lean_closure_set(v___f_1411_, 1, v_val_1397_);
lean_closure_set(v___f_1411_, 2, v___x_1410_);
v___x_1412_ = lean_box(0);
v_a_1413_ = lean_array_uget_borrowed(v_as_1398_, v_i_1400_);
v___x_1414_ = lean_box(0);
lean_inc(v_a_1413_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_unusedSimpArgs_spec__5(v___f_1408_, v___f_1411_, v___x_1414_, v_a_1413_, v___y_1402_, v___y_1403_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
size_t v___x_1417_; size_t v___x_1418_; 
lean_dec(v___y_1415_);
v___x_1417_ = ((size_t)1ULL);
v___x_1418_ = lean_usize_add(v_i_1400_, v___x_1417_);
v_i_1400_ = v___x_1418_;
v_b_1401_ = v___x_1412_;
goto _start;
}
else
{
lean_dec(v_val_1397_);
struct lean_results_1 _res = {v___y_1415_, v___y_1416_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7___boxed(lean_object* v___x_1421_, lean_object* v_val_1422_, lean_object* v_as_1423_, lean_object* v_sz_1424_, lean_object* v_i_1425_, lean_object* v_b_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
uint8_t v___x_13137__boxed_1430_; size_t v_sz_boxed_1431_; size_t v_i_boxed_1432_; lean_object* v_res_1433_; 
v___x_13137__boxed_1430_ = lean_unbox(v___x_1421_);
v_sz_boxed_1431_ = lean_unbox_usize(v_sz_1424_);
lean_dec(v_sz_1424_);
v_i_boxed_1432_ = lean_unbox_usize(v_i_1425_);
lean_dec(v_i_1425_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(v___x_13137__boxed_1430_, v_val_1422_, v_as_1423_, v_sz_boxed_1431_, v_i_boxed_1432_, v_b_1426_, v___y_1427_, v___y_1428_);
v_res_1433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1433_, 0, _res.v0);
}
lean_dec(v___y_1428_);
lean_dec_ref(v___y_1427_);
lean_dec_ref(v_as_1423_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(lean_object* v_as_1434_, size_t v_lo_1435_, size_t v_hi_1436_, size_t v_i_1437_, size_t v_k_1438_){
_start:
{
uint8_t v___x_1439_; 
v___x_1439_ = lean_usize_dec_lt(v_k_1438_, v_hi_1436_);
if (v___x_1439_ == 0)
{
uint8_t v___x_1440_; 
v___x_1440_ = lean_usize_dec_eq(v_lo_1435_, v_hi_1436_);
if (v___x_1440_ == 0)
{
lean_object* v_as_1441_; uint8_t v___x_1442_; 
v_as_1441_ = lean_array_uswap(v_as_1434_, v_i_1437_, v_hi_1436_);
v___x_1442_ = lean_usize_dec_le(v_hi_1436_, v_i_1437_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; size_t v___x_1444_; size_t v___x_1445_; 
v___x_1443_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v_as_1441_, v_lo_1435_, v_i_1437_, v_lo_1435_, v_lo_1435_);
v___x_1444_ = ((size_t)1ULL);
v___x_1445_ = lean_usize_add(v_i_1437_, v___x_1444_);
v_as_1434_ = v___x_1443_;
v_lo_1435_ = v___x_1445_;
v_i_1437_ = v___x_1445_;
v_k_1438_ = v___x_1445_;
goto _start;
}
else
{
return v_as_1441_;
}
}
else
{
return v_as_1434_;
}
}
else
{
lean_object* v___y_1448_; uint8_t v___x_1460_; 
v___x_1460_ = lean_usize_dec_eq(v_k_1438_, v_lo_1435_);
if (v___x_1460_ == 0)
{
v___y_1448_ = v_as_1434_;
goto v___jp_1447_;
}
else
{
size_t v___x_1461_; size_t v___x_1462_; size_t v___x_1463_; size_t v_mid_1464_; lean_object* v___y_1466_; lean_object* v___y_1472_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___x_1461_ = lean_usize_sub(v_hi_1436_, v_lo_1435_);
v___x_1462_ = ((size_t)1ULL);
v___x_1463_ = lean_usize_shift_right(v___x_1461_, v___x_1462_);
v_mid_1464_ = lean_usize_add(v_lo_1435_, v___x_1463_);
v___x_1477_ = lean_array_uget_borrowed(v_as_1434_, v_mid_1464_);
v___x_1478_ = lean_array_uget_borrowed(v_as_1434_, v_lo_1435_);
v___x_1479_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1477_, v___x_1478_);
if (v___x_1479_ == 0)
{
v___y_1472_ = v_as_1434_;
goto v___jp_1471_;
}
else
{
lean_object* v___x_1480_; 
v___x_1480_ = lean_array_uswap(v_as_1434_, v_lo_1435_, v_mid_1464_);
v___y_1472_ = v___x_1480_;
goto v___jp_1471_;
}
v___jp_1465_:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v___x_1469_; 
v___x_1467_ = lean_array_uget_borrowed(v___y_1466_, v_mid_1464_);
v___x_1468_ = lean_array_uget_borrowed(v___y_1466_, v_hi_1436_);
v___x_1469_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1467_, v___x_1468_);
if (v___x_1469_ == 0)
{
v___y_1448_ = v___y_1466_;
goto v___jp_1447_;
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_array_uswap(v___y_1466_, v_mid_1464_, v_hi_1436_);
v___y_1448_ = v___x_1470_;
goto v___jp_1447_;
}
}
v___jp_1471_:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; uint8_t v___x_1475_; 
v___x_1473_ = lean_array_uget_borrowed(v___y_1472_, v_hi_1436_);
v___x_1474_ = lean_array_uget_borrowed(v___y_1472_, v_lo_1435_);
v___x_1475_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1473_, v___x_1474_);
if (v___x_1475_ == 0)
{
v___y_1466_ = v___y_1472_;
goto v___jp_1465_;
}
else
{
lean_object* v___x_1476_; 
v___x_1476_ = lean_array_uswap(v___y_1472_, v_lo_1435_, v_hi_1436_);
v___y_1466_ = v___x_1476_;
goto v___jp_1465_;
}
}
}
v___jp_1447_:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; uint8_t v___x_1451_; 
v___x_1449_ = lean_array_uget_borrowed(v___y_1448_, v_k_1438_);
v___x_1450_ = lean_array_uget_borrowed(v___y_1448_, v_hi_1436_);
v___x_1451_ = l_Lean_Linter_unusedSimpArgs___lam__0(v___x_1449_, v___x_1450_);
if (v___x_1451_ == 0)
{
size_t v___x_1452_; size_t v___x_1453_; 
v___x_1452_ = ((size_t)1ULL);
v___x_1453_ = lean_usize_add(v_k_1438_, v___x_1452_);
v_as_1434_ = v___y_1448_;
v_k_1438_ = v___x_1453_;
goto _start;
}
else
{
lean_object* v___x_1455_; size_t v___x_1456_; size_t v___x_1457_; size_t v___x_1458_; 
v___x_1455_ = lean_array_uswap(v___y_1448_, v_i_1437_, v_k_1438_);
v___x_1456_ = ((size_t)1ULL);
v___x_1457_ = lean_usize_add(v_i_1437_, v___x_1456_);
v___x_1458_ = lean_usize_add(v_k_1438_, v___x_1456_);
v_as_1434_ = v___x_1455_;
v_i_1437_ = v___x_1457_;
v_k_1438_ = v___x_1458_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg___boxed(lean_object* v_as_1481_, lean_object* v_lo_1482_, lean_object* v_hi_1483_, lean_object* v_i_1484_, lean_object* v_k_1485_){
_start:
{
size_t v_lo_boxed_1486_; size_t v_hi_boxed_1487_; size_t v_i_boxed_1488_; size_t v_k_boxed_1489_; lean_object* v_res_1490_; 
v_lo_boxed_1486_ = lean_unbox_usize(v_lo_1482_);
lean_dec(v_lo_1482_);
v_hi_boxed_1487_ = lean_unbox_usize(v_hi_1483_);
lean_dec(v_hi_1483_);
v_i_boxed_1488_ = lean_unbox_usize(v_i_1484_);
lean_dec(v_i_1484_);
v_k_boxed_1489_ = lean_unbox_usize(v_k_1485_);
lean_dec(v_k_1485_);
v_res_1490_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v_as_1481_, v_lo_boxed_1486_, v_hi_boxed_1487_, v_i_boxed_1488_, v_k_boxed_1489_);
return v_res_1490_;
}
}
static lean_object* _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1491_ = lean_box(0);
v___x_1492_ = lean_unsigned_to_nat(16u);
v___x_1493_ = lean_mk_array(v___x_1492_, v___x_1491_);
return v___x_1493_;
}
}
static lean_object* _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1494_ = lean_obj_once(&l_Lean_Linter_unusedSimpArgs___lam__1___closed__0, &l_Lean_Linter_unusedSimpArgs___lam__1___closed__0_once, _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__0);
v___x_1495_ = lean_unsigned_to_nat(0u);
v___x_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
lean_ctor_set(v___x_1496_, 1, v___x_1494_);
return v___x_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_unusedSimpArgs___lam__1(lean_object* v___f_1497_, lean_object* v_cmdStx_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
lean_object* v___y_1502_; uint8_t v___y_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0(v___y_1499_, v___y_1500_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
v___x_1504_ = l_Lean_Elab_Tactic_linter_unusedSimpArgs;
v___x_1505_ = l_Lean_Linter_getLinterValue(v___x_1504_, v___y_1502_);
lean_dec(v___y_1502_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; uint8_t v_tag_1507_; 
lean_dec_ref(v___f_1497_);
v___x_1506_ = lean_box(0);
v_tag_1507_ = 0;
struct lean_results_1 _res = {v___x_1506_, v_tag_1507_};
return _res;
}
else
{
uint8_t v___x_1508_; lean_object* v___x_1509_; 
v___x_1508_ = 0;
v___x_1509_ = l_Lean_Syntax_getRange_x3f(v_cmdStx_1498_, v___x_1508_);
if (lean_obj_tag(v___x_1509_) == 1)
{
lean_object* v___x_1510_; lean_object* v_infoState_1511_; lean_object* v_trees_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; size_t v_sz_1518_; size_t v___x_1519_; lean_object* v___y_1520_; uint8_t v___y_1521_; 
lean_dec_ref_known(v___x_1509_, 1);
v___x_1510_ = lean_st_ref_get(v___y_1500_);
v_infoState_1511_ = lean_ctor_get(v___x_1510_, 8);
lean_inc_ref(v_infoState_1511_);
lean_dec(v___x_1510_);
v_trees_1512_ = lean_ctor_get(v_infoState_1511_, 2);
lean_inc_ref(v_trees_1512_);
lean_dec_ref(v_infoState_1511_);
v___x_1513_ = l_Lean_PersistentArray_toArray___redArg(v_trees_1512_);
lean_dec_ref(v_trees_1512_);
v___x_1514_ = lean_unsigned_to_nat(0u);
v___x_1515_ = lean_obj_once(&l_Lean_Linter_unusedSimpArgs___lam__1___closed__1, &l_Lean_Linter_unusedSimpArgs___lam__1___closed__1_once, _init_l_Lean_Linter_unusedSimpArgs___lam__1___closed__1);
v___x_1516_ = lean_st_mk_ref(v___x_1515_);
v___x_1517_ = lean_box(0);
v_sz_1518_ = lean_array_size(v___x_1513_);
v___x_1519_ = ((size_t)0ULL);
lean_inc(v___x_1516_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__7(v___x_1505_, v___x_1516_, v___x_1513_, v_sz_1518_, v___x_1519_, v___x_1517_, v___y_1499_, v___y_1500_);
v___y_1520_ = _res.v0;
v___y_1521_ = _res.v1;
}
lean_dec_ref(v___x_1513_);
if (v___y_1521_ == 0)
{
lean_object* v___x_1522_; lean_object* v___y_1524_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1548_; lean_object* v_size_1554_; lean_object* v_buckets_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
lean_dec(v___y_1520_);
v___x_1522_ = lean_st_ref_get(v___x_1516_);
lean_dec(v___x_1516_);
v_size_1554_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_size_1554_);
v_buckets_1555_ = lean_ctor_get(v___x_1522_, 1);
lean_inc_ref(v_buckets_1555_);
lean_dec(v___x_1522_);
v___x_1556_ = lean_mk_empty_array_with_capacity(v_size_1554_);
lean_dec(v_size_1554_);
v___x_1557_ = lean_array_get_size(v_buckets_1555_);
v___x_1558_ = lean_nat_dec_lt(v___x_1514_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_dec_ref(v_buckets_1555_);
v___y_1548_ = v___x_1556_;
goto v___jp_1547_;
}
else
{
size_t v___x_1559_; lean_object* v___x_1560_; 
v___x_1559_ = lean_usize_of_nat(v___x_1557_);
v___x_1560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_unusedSimpArgs_spec__11(v_buckets_1555_, v___x_1519_, v___x_1559_, v___x_1556_);
lean_dec_ref(v_buckets_1555_);
v___y_1548_ = v___x_1560_;
goto v___jp_1547_;
}
v___jp_1523_:
{
size_t v_sz_1525_; lean_object* v___y_1526_; uint8_t v___y_1527_; 
v_sz_1525_ = lean_array_size(v___y_1524_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_unusedSimpArgs_spec__8(v___y_1524_, v_sz_1525_, v___x_1519_, v___x_1517_, v___y_1499_, v___y_1500_);
v___y_1526_ = _res.v0;
v___y_1527_ = _res.v1;
}
lean_dec_ref(v___y_1524_);
if (v___y_1527_ == 0)
{
uint8_t v_tag_1528_; 
lean_dec(v___y_1526_);
v_tag_1528_ = 0;
struct lean_results_1 _res = {v___x_1517_, v_tag_1528_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1526_, v___y_1527_};
return _res;
}
}
v___jp_1529_:
{
size_t v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1534_ = lean_usize_of_nat(v___y_1530_);
v___x_1535_ = lean_usize_to_nat(v___x_1534_);
v___x_1536_ = lean_nat_dec_eq(v___x_1535_, v___y_1530_);
lean_dec(v___x_1535_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; 
v___x_1537_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1497_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1533_);
lean_dec(v___y_1530_);
v___y_1524_ = v___x_1537_;
goto v___jp_1523_;
}
else
{
size_t v_lo_1538_; size_t v_hi_1539_; lean_object* v___x_1540_; 
lean_dec(v___y_1530_);
lean_dec_ref(v___f_1497_);
v_lo_1538_ = lean_usize_of_nat(v___y_1532_);
lean_dec(v___y_1532_);
v_hi_1539_ = lean_usize_of_nat(v___y_1533_);
lean_dec(v___y_1533_);
v___x_1540_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v___y_1531_, v_lo_1538_, v_hi_1539_, v_lo_1538_, v_lo_1538_);
v___y_1524_ = v___x_1540_;
goto v___jp_1523_;
}
}
v___jp_1541_:
{
uint8_t v___x_1546_; 
v___x_1546_ = lean_nat_dec_le(v___y_1545_, v___y_1542_);
if (v___x_1546_ == 0)
{
lean_dec(v___y_1542_);
lean_inc(v___y_1545_);
v___y_1530_ = v___y_1543_;
v___y_1531_ = v___y_1544_;
v___y_1532_ = v___y_1545_;
v___y_1533_ = v___y_1545_;
goto v___jp_1529_;
}
else
{
v___y_1530_ = v___y_1543_;
v___y_1531_ = v___y_1544_;
v___y_1532_ = v___y_1545_;
v___y_1533_ = v___y_1542_;
goto v___jp_1529_;
}
}
v___jp_1547_:
{
lean_object* v___x_1549_; uint8_t v___x_1550_; 
v___x_1549_ = lean_array_get_size(v___y_1548_);
v___x_1550_ = lean_nat_dec_eq(v___x_1549_, v___x_1514_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; lean_object* v___x_1552_; uint8_t v___x_1553_; 
v___x_1551_ = lean_unsigned_to_nat(1u);
v___x_1552_ = lean_nat_sub(v___x_1549_, v___x_1551_);
v___x_1553_ = lean_nat_dec_le(v___x_1514_, v___x_1552_);
if (v___x_1553_ == 0)
{
lean_inc(v___x_1552_);
v___y_1542_ = v___x_1552_;
v___y_1543_ = v___x_1549_;
v___y_1544_ = v___y_1548_;
v___y_1545_ = v___x_1552_;
goto v___jp_1541_;
}
else
{
v___y_1542_ = v___x_1552_;
v___y_1543_ = v___x_1549_;
v___y_1544_ = v___y_1548_;
v___y_1545_ = v___x_1514_;
goto v___jp_1541_;
}
}
else
{
lean_dec_ref(v___f_1497_);
v___y_1524_ = v___y_1548_;
goto v___jp_1523_;
}
}
}
else
{
lean_dec(v___x_1516_);
lean_dec_ref(v___f_1497_);
struct lean_results_1 _res = {v___y_1520_, v___y_1521_};
return _res;
}
}
else
{
lean_object* v___x_1561_; uint8_t v_tag_1562_; 
lean_dec(v___x_1509_);
lean_dec_ref(v___f_1497_);
v___x_1561_ = lean_box(0);
v_tag_1562_ = 0;
struct lean_results_1 _res = {v___x_1561_, v_tag_1562_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_unusedSimpArgs___lam__1___boxed(lean_object* v___f_1563_, lean_object* v_cmdStx_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
lean_object* v_res_1568_; 
{
struct lean_results_1 _res = l_Lean_Linter_unusedSimpArgs___lam__1(v___f_1563_, v_cmdStx_1564_, v___y_1565_, v___y_1566_);
v_res_1568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1568_, 0, _res.v0);
}
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v_cmdStx_1564_);
return v_res_1568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0(lean_object* v_o_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___redArg(v_o_1582_, v___y_1584_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0___boxed(lean_object* v_o_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_unusedSimpArgs_spec__0_spec__0(v_o_1588_, v___y_1589_, v___y_1590_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1(lean_object* v_00_u03b2_1593_, lean_object* v_m_1594_, lean_object* v_a_1595_, lean_object* v_b_1596_){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1___redArg(v_m_1594_, v_a_1595_, v_b_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2(lean_object* v_00_u03b2_1598_, lean_object* v_m_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v___x_1601_; 
v___x_1601_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___redArg(v_m_1599_, v_a_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2___boxed(lean_object* v_00_u03b2_1602_, lean_object* v_m_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2(v_00_u03b2_1602_, v_m_1603_, v_a_1604_);
lean_dec_ref(v_a_1604_);
lean_dec_ref(v_m_1603_);
return v_res_1605_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4(lean_object* v_00_u03b1_1606_, lean_object* v_ref_1607_, lean_object* v_msg_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___redArg(v_ref_1607_, v_msg_1608_, v___y_1609_, v___y_1610_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4___boxed(lean_object* v_00_u03b1_1614_, lean_object* v_ref_1615_, lean_object* v_msg_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v_res_1620_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4(v_00_u03b1_1614_, v_ref_1615_, v_msg_1616_, v___y_1617_, v___y_1618_);
v_res_1620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1620_, 0, _res.v0);
}
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v_ref_1615_);
return v_res_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6(lean_object* v_upperBound_1621_, lean_object* v_snd_1622_, lean_object* v_fst_1623_, lean_object* v_inst_1624_, lean_object* v_R_1625_, lean_object* v_a_1626_, lean_object* v_b_1627_, lean_object* v_c_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___redArg(v_upperBound_1621_, v_snd_1622_, v_fst_1623_, v_a_1626_, v_b_1627_, v___y_1629_, v___y_1630_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6___boxed(lean_object* v_upperBound_1634_, lean_object* v_snd_1635_, lean_object* v_fst_1636_, lean_object* v_inst_1637_, lean_object* v_R_1638_, lean_object* v_a_1639_, lean_object* v_b_1640_, lean_object* v_c_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
lean_object* v_res_1645_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Linter_unusedSimpArgs_spec__6(v_upperBound_1634_, v_snd_1635_, v_fst_1636_, v_inst_1637_, v_R_1638_, v_a_1639_, v_b_1640_, v_c_1641_, v___y_1642_, v___y_1643_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v_snd_1635_);
lean_dec(v_upperBound_1634_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9(lean_object* v_n_1646_, lean_object* v_as_1647_, size_t v_lo_1648_, size_t v_hi_1649_, size_t v_i_1650_, size_t v_k_1651_, lean_object* v_hli_1652_, lean_object* v_hik_1653_, lean_object* v_hkh_1654_, lean_object* v_hhn_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___redArg(v_as_1647_, v_lo_1648_, v_hi_1649_, v_i_1650_, v_k_1651_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9___boxed(lean_object* v_n_1657_, lean_object* v_as_1658_, lean_object* v_lo_1659_, lean_object* v_hi_1660_, lean_object* v_i_1661_, lean_object* v_k_1662_, lean_object* v_hli_1663_, lean_object* v_hik_1664_, lean_object* v_hkh_1665_, lean_object* v_hhn_1666_){
_start:
{
size_t v_lo_boxed_1667_; size_t v_hi_boxed_1668_; size_t v_i_boxed_1669_; size_t v_k_boxed_1670_; lean_object* v_res_1671_; 
v_lo_boxed_1667_ = lean_unbox_usize(v_lo_1659_);
lean_dec(v_lo_1659_);
v_hi_boxed_1668_ = lean_unbox_usize(v_hi_1660_);
lean_dec(v_hi_1660_);
v_i_boxed_1669_ = lean_unbox_usize(v_i_1661_);
lean_dec(v_i_1661_);
v_k_boxed_1670_ = lean_unbox_usize(v_k_1662_);
lean_dec(v_k_1662_);
v_res_1671_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_unusedSimpArgs_spec__9(v_n_1657_, v_as_1658_, v_lo_boxed_1667_, v_hi_boxed_1668_, v_i_boxed_1669_, v_k_boxed_1670_, v_hli_1663_, v_hik_1664_, v_hkh_1665_, v_hhn_1666_);
lean_dec(v_n_1657_);
return v_res_1671_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2(lean_object* v_00_u03b2_1672_, lean_object* v_a_1673_, lean_object* v_x_1674_){
_start:
{
uint8_t v___x_1675_; 
v___x_1675_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___redArg(v_a_1673_, v_x_1674_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1676_, lean_object* v_a_1677_, lean_object* v_x_1678_){
_start:
{
uint8_t v_res_1679_; lean_object* v_r_1680_; 
v_res_1679_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__2(v_00_u03b2_1676_, v_a_1677_, v_x_1678_);
lean_dec(v_x_1678_);
lean_dec_ref(v_a_1677_);
v_r_1680_ = lean_box(v_res_1679_);
return v_r_1680_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3(lean_object* v_00_u03b2_1681_, lean_object* v_data_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3___redArg(v_data_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4(lean_object* v_00_u03b2_1684_, lean_object* v_a_1685_, lean_object* v_b_1686_, lean_object* v_x_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__4___redArg(v_a_1685_, v_b_1686_, v_x_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6(lean_object* v_00_u03b2_1689_, lean_object* v_a_1690_, lean_object* v_x_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___redArg(v_a_1690_, v_x_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6___boxed(lean_object* v_00_u03b2_1693_, lean_object* v_a_1694_, lean_object* v_x_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Linter_unusedSimpArgs_spec__2_spec__6(v_00_u03b2_1693_, v_a_1694_, v_x_1695_);
lean_dec(v_x_1695_);
lean_dec_ref(v_a_1694_);
return v_res_1696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11(lean_object* v_msgData_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___redArg(v_msgData_1697_, v___y_1699_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11___boxed(lean_object* v_msgData_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__11(v_msgData_1703_, v___y_1704_, v___y_1705_);
v_res_1707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1707_, 0, _res.v0);
}
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
return v_res_1707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9(lean_object* v_00_u03b1_1708_, lean_object* v_msg_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___redArg(v_msg_1709_, v___y_1710_, v___y_1711_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9___boxed(lean_object* v_00_u03b1_1715_, lean_object* v_msg_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
lean_object* v_res_1720_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9(v_00_u03b1_1715_, v_msg_1716_, v___y_1717_, v___y_1718_);
v_res_1720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1720_, 0, _res.v0);
}
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1721_, lean_object* v_i_1722_, lean_object* v_source_1723_, lean_object* v_target_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4___redArg(v_i_1722_, v_source_1723_, v_target_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12(lean_object* v_msgData_1726_, lean_object* v_macroStack_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___redArg(v_msgData_1726_, v_macroStack_1727_, v___y_1729_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12___boxed(lean_object* v_msgData_1733_, lean_object* v_macroStack_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Linter_unusedSimpArgs_spec__4_spec__9_spec__12(v_msgData_1733_, v_macroStack_1734_, v___y_1735_, v___y_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16(lean_object* v_00_u03b2_1739_, lean_object* v_x_1740_, lean_object* v_x_1741_){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_unusedSimpArgs_spec__1_spec__3_spec__4_spec__16___redArg(v_x_1740_, v_x_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = ((lean_object*)(l_Lean_Linter_unusedSimpArgs));
return l_Lean_Elab_Command_addLinter(v___x_1744_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2____boxed(lean_object* v_a_1747_){
_start:
{
lean_object* v_res_1748_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2_();
v_res_1748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1748_, 0, _res.v0);
}
return v_res_1748_;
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
res = l___private_Lean_Linter_UnusedSimpArgs_0__Lean_Linter_initFn_00___x40_Lean_Linter_UnusedSimpArgs_2198311501____hygCtx___hyg_2____boxed(lean_box(0));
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
