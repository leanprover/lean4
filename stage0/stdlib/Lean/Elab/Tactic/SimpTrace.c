// Lean compiler output
// Module: Lean.Elab.Tactic.SimpTrace
// Imports: public import Lean.Elab.ElabRules public import Lean.Elab.Tactic.Simp public import Lean.Meta.Tactic.TryThis public import Lean.LibrarySuggestions.Basic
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
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_mkCIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_setArgs(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_setArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Syntax_getKind(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_simpLocation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_expandLocation(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Simp_DischargeWrapper_with___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_unsetTrailing(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkSimpOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getSimpTheorems___boxed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkSimpContext(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Context_setAutoUnfold(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_LibrarySuggestions_select(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabSimpConfig___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_withSimpDiagnostics___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_dsimpGoal(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getNondepPropHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getFVarIds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_mkSimpContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray3___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "configItem"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "posConfigItem"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "suggestions"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(64, 179, 144, 54, 113, 159, 205, 78)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "locals"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(87, 30, 159, 74, 102, 214, 91, 131)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__8_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_mkSimpCallStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_mkSimpCallStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpLemma"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value_aux_2),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 215, 101, 250, 181, 108, 118, 102)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__5___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__9(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__5(lean_object*, lean_object*);
static const lean_array_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__0_value;
static const lean_string_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected identifier"};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__1 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__1_value;
static const lean_ctor_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__1_value)}};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__2 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__2_value;
static const lean_ctor_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__2_value)}};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__3 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1___closed__0 = (const lean_object*)&l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_getSimpTheorems___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6_value;
static const lean_array_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "only"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "simpAutoUnfold"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "simp!"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__9_value)}};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__12_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "simpArgs"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__13_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "simpTraceArgsRest"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__14_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace___lam__2(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalSimpTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpTrace"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 96, 113, 105, 41, 106, 130, 154)}};
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_evalSimpTrace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_evalSimpTrace___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_evalSimpTrace___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpTrace___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "evalSimpTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 84, 117, 30, 74, 67, 74, 164)}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(25) << 1) | 1)),((lean_object*)(((size_t)(28) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(40) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__0_value),((lean_object*)(((size_t)(28) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(25) << 1) | 1)),((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(25) << 1) | 1)),((lean_object*)(((size_t)(45) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__3_value),((lean_object*)(((size_t)(32) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__4_value),((lean_object*)(((size_t)(45) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__4;
static lean_once_cell_t l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "simpAll"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "simp_all"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "simpAllAutoUnfold"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simp_all!"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7_value)}};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "dsimpArgs"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__11_value;
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "simpAllTraceArgsRest"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalSimpAllTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "simpAllTrace"};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(126, 138, 193, 72, 181, 178, 244, 77)}};
static const lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpAllTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "evalSimpAllTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 255, 119, 44, 227, 45, 220, 224)}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(42) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(58) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__0_value),((lean_object*)(((size_t)(31) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(42) << 1) | 1)),((lean_object*)(((size_t)(35) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(42) << 1) | 1)),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__3_value),((lean_object*)(((size_t)(35) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__4_value),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_dsimpLocation_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_dsimpLocation_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_dsimpLocation_x27___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_dsimpLocation_x27___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_dsimpLocation_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_dsimpLocation_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dsimp"};
static const lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "dsimpAutoUnfold"};
static const lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "dsimp!"};
static const lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "dsimpTraceArgsRest"};
static const lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalDSimpTrace___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_evalDSimpTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dsimpTrace"};
static const lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 29, 147, 115, 237, 79, 62, 93)}};
static const lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_evalDSimpTrace___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalDSimpTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "evalDSimpTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 218, 74, 127, 38, 51, 185, 136)}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(82) << 1) | 1)),((lean_object*)(((size_t)(29) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(95) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__0_value),((lean_object*)(((size_t)(29) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(82) << 1) | 1)),((lean_object*)(((size_t)(33) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(82) << 1) | 1)),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__3_value),((lean_object*)(((size_t)(33) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__4_value),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0(lean_object* v_as_12_, size_t v_i_13_, size_t v_stop_14_, lean_object* v_b_15_){
_start:
{
lean_object* v___y_17_; uint8_t v___x_21_; 
v___x_21_ = lean_usize_dec_eq(v_i_13_, v_stop_14_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_22_ = lean_unsigned_to_nat(0u);
v___x_23_ = lean_array_uget_borrowed(v_as_12_, v_i_13_);
v___x_24_ = l_Lean_Syntax_getArg(v___x_23_, v___x_22_);
lean_inc(v___x_23_);
v___x_25_ = l_Lean_Syntax_getKind(v___x_23_);
if (lean_obj_tag(v___x_25_) == 1)
{
lean_object* v_pre_26_; 
v_pre_26_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_pre_26_);
if (lean_obj_tag(v_pre_26_) == 1)
{
lean_object* v_pre_27_; 
v_pre_27_ = lean_ctor_get(v_pre_26_, 0);
lean_inc(v_pre_27_);
if (lean_obj_tag(v_pre_27_) == 1)
{
lean_object* v_pre_28_; 
v_pre_28_ = lean_ctor_get(v_pre_27_, 0);
lean_inc(v_pre_28_);
if (lean_obj_tag(v_pre_28_) == 1)
{
lean_object* v_pre_29_; 
v_pre_29_ = lean_ctor_get(v_pre_28_, 0);
if (lean_obj_tag(v_pre_29_) == 0)
{
lean_object* v_str_30_; lean_object* v_str_31_; lean_object* v_str_32_; lean_object* v_str_33_; lean_object* v___x_34_; uint8_t v___x_35_; 
v_str_30_ = lean_ctor_get(v___x_25_, 1);
lean_inc_ref(v_str_30_);
lean_dec_ref_known(v___x_25_, 2);
v_str_31_ = lean_ctor_get(v_pre_26_, 1);
lean_inc_ref(v_str_31_);
lean_dec_ref_known(v_pre_26_, 2);
v_str_32_ = lean_ctor_get(v_pre_27_, 1);
lean_inc_ref(v_str_32_);
lean_dec_ref_known(v_pre_27_, 2);
v_str_33_ = lean_ctor_get(v_pre_28_, 1);
lean_inc_ref(v_str_33_);
lean_dec_ref_known(v_pre_28_, 2);
v___x_34_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0));
v___x_35_ = lean_string_dec_eq(v_str_33_, v___x_34_);
lean_dec_ref(v_str_33_);
if (v___x_35_ == 0)
{
lean_object* v___x_36_; 
lean_dec_ref(v_str_32_);
lean_dec_ref(v_str_31_);
lean_dec_ref(v_str_30_);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_36_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_36_;
goto v___jp_16_;
}
else
{
lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_37_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1));
v___x_38_ = lean_string_dec_eq(v_str_32_, v___x_37_);
lean_dec_ref(v_str_32_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; 
lean_dec_ref(v_str_31_);
lean_dec_ref(v_str_30_);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_39_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_39_;
goto v___jp_16_;
}
else
{
lean_object* v___x_40_; uint8_t v___x_41_; 
v___x_40_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2));
v___x_41_ = lean_string_dec_eq(v_str_31_, v___x_40_);
lean_dec_ref(v_str_31_);
if (v___x_41_ == 0)
{
lean_object* v___x_42_; 
lean_dec_ref(v_str_30_);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_42_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_42_;
goto v___jp_16_;
}
else
{
lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_43_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__3));
v___x_44_ = lean_string_dec_eq(v_str_30_, v___x_43_);
lean_dec_ref(v_str_30_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; 
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_45_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_45_;
goto v___jp_16_;
}
else
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_46_ = lean_unsigned_to_nat(1u);
v___x_47_ = l_Lean_Syntax_getArg(v___x_24_, v___x_46_);
v___x_48_ = l_Lean_Syntax_getKind(v___x_24_);
if (lean_obj_tag(v___x_48_) == 1)
{
lean_object* v_pre_49_; 
v_pre_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc(v_pre_49_);
if (lean_obj_tag(v_pre_49_) == 1)
{
lean_object* v_pre_50_; 
v_pre_50_ = lean_ctor_get(v_pre_49_, 0);
lean_inc(v_pre_50_);
if (lean_obj_tag(v_pre_50_) == 1)
{
lean_object* v_pre_51_; 
v_pre_51_ = lean_ctor_get(v_pre_50_, 0);
lean_inc(v_pre_51_);
if (lean_obj_tag(v_pre_51_) == 1)
{
lean_object* v_pre_52_; 
v_pre_52_ = lean_ctor_get(v_pre_51_, 0);
if (lean_obj_tag(v_pre_52_) == 0)
{
lean_object* v_str_53_; lean_object* v_str_54_; lean_object* v_str_55_; lean_object* v_str_56_; uint8_t v___x_57_; 
v_str_53_ = lean_ctor_get(v___x_48_, 1);
lean_inc_ref(v_str_53_);
lean_dec_ref_known(v___x_48_, 2);
v_str_54_ = lean_ctor_get(v_pre_49_, 1);
lean_inc_ref(v_str_54_);
lean_dec_ref_known(v_pre_49_, 2);
v_str_55_ = lean_ctor_get(v_pre_50_, 1);
lean_inc_ref(v_str_55_);
lean_dec_ref_known(v_pre_50_, 2);
v_str_56_ = lean_ctor_get(v_pre_51_, 1);
lean_inc_ref(v_str_56_);
lean_dec_ref_known(v_pre_51_, 2);
v___x_57_ = lean_string_dec_eq(v_str_56_, v___x_34_);
lean_dec_ref(v_str_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; 
lean_dec_ref(v_str_55_);
lean_dec_ref(v_str_54_);
lean_dec_ref(v_str_53_);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_58_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_58_;
goto v___jp_16_;
}
else
{
uint8_t v___x_59_; 
v___x_59_ = lean_string_dec_eq(v_str_55_, v___x_37_);
lean_dec_ref(v_str_55_);
if (v___x_59_ == 0)
{
lean_object* v___x_60_; 
lean_dec_ref(v_str_54_);
lean_dec_ref(v_str_53_);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_60_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_60_;
goto v___jp_16_;
}
else
{
uint8_t v___x_61_; 
v___x_61_ = lean_string_dec_eq(v_str_54_, v___x_40_);
lean_dec_ref(v_str_54_);
if (v___x_61_ == 0)
{
lean_object* v___x_62_; 
lean_dec_ref(v_str_53_);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_62_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_62_;
goto v___jp_16_;
}
else
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__4));
v___x_64_ = lean_string_dec_eq(v_str_53_, v___x_63_);
lean_dec_ref(v_str_53_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; 
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_65_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_65_;
goto v___jp_16_;
}
else
{
lean_object* v___x_66_; lean_object* v_id_67_; lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_66_ = l_Lean_Syntax_getId(v___x_47_);
lean_dec(v___x_47_);
v_id_67_ = l_Lean_Name_eraseMacroScopes(v___x_66_);
lean_dec(v___x_66_);
v___x_68_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__6));
v___x_69_ = lean_name_eq(v_id_67_, v___x_68_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; uint8_t v___x_71_; 
v___x_70_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__8));
v___x_71_ = lean_name_eq(v_id_67_, v___x_70_);
lean_dec(v_id_67_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; 
lean_inc(v___x_23_);
v___x_72_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_72_;
goto v___jp_16_;
}
else
{
v___y_17_ = v_b_15_;
goto v___jp_16_;
}
}
else
{
lean_dec(v_id_67_);
v___y_17_ = v_b_15_;
goto v___jp_16_;
}
}
}
}
}
}
else
{
lean_object* v___x_73_; 
lean_dec_ref_known(v_pre_51_, 2);
lean_dec_ref_known(v_pre_50_, 2);
lean_dec_ref_known(v_pre_49_, 2);
lean_dec_ref_known(v___x_48_, 2);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_73_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_73_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_74_; 
lean_dec(v_pre_51_);
lean_dec_ref_known(v_pre_50_, 2);
lean_dec_ref_known(v_pre_49_, 2);
lean_dec_ref_known(v___x_48_, 2);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_74_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_74_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_75_; 
lean_dec_ref_known(v_pre_49_, 2);
lean_dec(v_pre_50_);
lean_dec_ref_known(v___x_48_, 2);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_75_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_75_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_76_; 
lean_dec(v_pre_49_);
lean_dec_ref_known(v___x_48_, 2);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_76_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_76_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_77_; 
lean_dec(v___x_48_);
lean_dec(v___x_47_);
lean_inc(v___x_23_);
v___x_77_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_77_;
goto v___jp_16_;
}
}
}
}
}
}
else
{
lean_object* v___x_78_; 
lean_dec_ref_known(v_pre_28_, 2);
lean_dec_ref_known(v_pre_27_, 2);
lean_dec_ref_known(v_pre_26_, 2);
lean_dec_ref_known(v___x_25_, 2);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_78_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_78_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_79_; 
lean_dec_ref_known(v_pre_27_, 2);
lean_dec(v_pre_28_);
lean_dec_ref_known(v_pre_26_, 2);
lean_dec_ref_known(v___x_25_, 2);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_79_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_79_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_80_; 
lean_dec(v_pre_27_);
lean_dec_ref_known(v_pre_26_, 2);
lean_dec_ref_known(v___x_25_, 2);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_80_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_80_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_81_; 
lean_dec_ref_known(v___x_25_, 2);
lean_dec(v_pre_26_);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_81_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_81_;
goto v___jp_16_;
}
}
else
{
lean_object* v___x_82_; 
lean_dec(v___x_25_);
lean_dec(v___x_24_);
lean_inc(v___x_23_);
v___x_82_ = lean_array_push(v_b_15_, v___x_23_);
v___y_17_ = v___x_82_;
goto v___jp_16_;
}
}
else
{
return v_b_15_;
}
v___jp_16_:
{
size_t v___x_18_; size_t v___x_19_; 
v___x_18_ = ((size_t)1ULL);
v___x_19_ = lean_usize_add(v_i_13_, v___x_18_);
v_i_13_ = v___x_19_;
v_b_15_ = v___y_17_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___boxed(lean_object* v_as_83_, lean_object* v_i_84_, lean_object* v_stop_85_, lean_object* v_b_86_){
_start:
{
size_t v_i_boxed_87_; size_t v_stop_boxed_88_; lean_object* v_res_89_; 
v_i_boxed_87_ = lean_unbox_usize(v_i_84_);
lean_dec(v_i_84_);
v_stop_boxed_88_ = lean_unbox_usize(v_stop_85_);
lean_dec(v_stop_85_);
v_res_89_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0(v_as_83_, v_i_boxed_87_, v_stop_boxed_88_, v_b_86_);
lean_dec_ref(v_as_83_);
return v_res_89_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg(lean_object* v_cfg_92_){
_start:
{
lean_object* v___x_94_; lean_object* v_nullNode_95_; lean_object* v___y_97_; lean_object* v_configItems_101_; lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_94_ = lean_unsigned_to_nat(0u);
v_nullNode_95_ = l_Lean_Syntax_getArg(v_cfg_92_, v___x_94_);
v_configItems_101_ = l_Lean_Syntax_getArgs(v_nullNode_95_);
v___x_102_ = lean_array_get_size(v_configItems_101_);
v___x_103_ = ((lean_object*)(l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0));
v___x_104_ = lean_nat_dec_lt(v___x_94_, v___x_102_);
if (v___x_104_ == 0)
{
lean_dec_ref(v_configItems_101_);
v___y_97_ = v___x_103_;
goto v___jp_96_;
}
else
{
size_t v___x_105_; size_t v___x_106_; lean_object* v___x_107_; 
v___x_105_ = ((size_t)0ULL);
v___x_106_ = lean_usize_of_nat(v___x_102_);
v___x_107_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0(v_configItems_101_, v___x_105_, v___x_106_, v___x_103_);
lean_dec_ref(v_configItems_101_);
v___y_97_ = v___x_107_;
goto v___jp_96_;
}
v___jp_96_:
{
lean_object* v_newNullNode_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v_newNullNode_98_ = l_Lean_Syntax_setArgs(v_nullNode_95_, v___y_97_);
v___x_99_ = l_Lean_Syntax_setArg(v_cfg_92_, v___x_94_, v_newNullNode_98_);
v_tag_100_ = 0;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___boxed(lean_object* v_cfg_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg(v_cfg_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig(lean_object* v_cfg_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
return l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg(v_cfg_111_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___boxed(lean_object* v_cfg_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v_res_125_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig(v_cfg_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_mkSimpCallStx(lean_object* v_stx_126_, lean_object* v_usedSimps_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_stx_133_; lean_object* v___y_134_; uint8_t v___y_135_; 
v_stx_133_ = l_Lean_Syntax_unsetTrailing(v_stx_126_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpOnly(v_stx_133_, v_usedSimps_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
if (v___y_135_ == 0)
{
uint8_t v_tag_136_; 
v_tag_136_ = 0;
struct lean_results_1 _res = {v___y_134_, v_tag_136_};
return _res;
}
else
{
uint8_t v_tag_137_; 
v_tag_137_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_137_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_mkSimpCallStx___boxed(lean_object* v_stx_138_, lean_object* v_usedSimps_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpCallStx(v_stx_138_, v_usedSimps_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec_ref(v_usedSimps_139_);
return v_res_145_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_box(0);
v___x_147_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_148_, 0, v___x_147_);
lean_ctor_set(v___x_148_, 1, v___x_146_);
return v___x_148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg(){
_start:
{
lean_object* v___x_150_; uint8_t v_tag_151_; 
v___x_150_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___closed__0);
v_tag_151_ = 1;
struct lean_results_1 _res = {v___x_150_, v_tag_151_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg___boxed(lean_object* v___y_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
return v_res_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0(lean_object* v_00_u03b1_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___boxed(lean_object* v_00_u03b1_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0(v_00_u03b1_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
return v_res_176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace___lam__0(uint8_t v___x_177_, lean_object* v_x_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
uint8_t v_tag_184_; lean_object* v___x_185_; 
v_tag_184_ = 0;
v___x_185_ = lean_box(v___x_177_);
struct lean_results_1 _res = {v___x_185_, v_tag_184_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__0___boxed(lean_object* v___x_186_, lean_object* v_x_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
uint8_t v___x_27350__boxed_193_; lean_object* v_res_194_; 
v___x_27350__boxed_193_ = lean_unbox(v___x_186_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalSimpTrace___lam__0(v___x_27350__boxed_193_, v_x_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v_res_194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_194_, 0, _res.v0);
}
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
lean_dec(v_x_187_);
return v_res_194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace___lam__1(lean_object* v___y_195_, lean_object* v___x_196_, uint8_t v___x_197_, lean_object* v___y_198_, lean_object* v_simprocs_199_, lean_object* v_discharge_x3f_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
if (!lean_is_scalar(v___y_195_))
{
lean_object* v_val_214_; lean_object* v___x_215_; 
v_val_214_ = lean_ctor_get(v___y_195_, 0);
v___x_215_ = l_Lean_Elab_Tactic_expandLocation(v_val_214_);
return l_Lean_Elab_Tactic_simpLocation(v___y_198_, v_simprocs_199_, v_discharge_x3f_200_, v___x_215_, v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
}
else
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = lean_mk_empty_array_with_capacity(v___x_196_);
v___x_211_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set_uint8(v___x_211_, sizeof(void*)*1, v___x_197_);
return l_Lean_Elab_Tactic_simpLocation(v___y_198_, v_simprocs_199_, v_discharge_x3f_200_, v___x_211_, v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__1___boxed(lean_object* v___y_218_, lean_object* v___x_219_, lean_object* v___x_220_, lean_object* v___y_221_, lean_object* v_simprocs_222_, lean_object* v_discharge_x3f_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
uint8_t v___x_27381__boxed_233_; lean_object* v_res_234_; 
v___x_27381__boxed_233_ = lean_unbox(v___x_220_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalSimpTrace___lam__1(v___y_218_, v___x_219_, v___x_27381__boxed_233_, v___y_221_, v_simprocs_222_, v_discharge_x3f_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_);
v_res_234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_234_, 0, _res.v0);
}
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
lean_dec(v___y_227_);
lean_dec_ref(v___y_226_);
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___x_219_);
lean_dec(v___y_218_);
return v_res_234_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = l_Array_mkArray0___redArg();
return v___x_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg(lean_object* v___x_245_, lean_object* v_as_x27_246_, lean_object* v_b_247_, lean_object* v___y_248_){
_start:
{
if (!lean_is_scalar(v_as_x27_246_))
{
lean_object* v_head_251_; lean_object* v_tail_252_; lean_object* v_ref_253_; uint8_t v___x_254_; uint8_t v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v_head_251_ = lean_ctor_get(v_as_x27_246_, 0);
v_tail_252_ = lean_ctor_get(v_as_x27_246_, 1);
v_ref_253_ = lean_ctor_get(v___y_248_, 2);
v___x_254_ = 1;
v___x_255_ = 0;
v___x_256_ = l_Lean_SourceInfo_fromRef(v_ref_253_, v___x_255_);
v___x_257_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1));
v___x_258_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_259_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
lean_inc(v___x_256_);
v___x_260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_260_, 0, v___x_256_);
lean_ctor_set(v___x_260_, 1, v___x_258_);
lean_ctor_set(v___x_260_, 2, v___x_259_);
lean_inc(v_head_251_);
v___x_261_ = l_Lean_mkCIdentFrom(v___x_245_, v_head_251_, v___x_254_);
lean_inc_ref(v___x_260_);
v___x_262_ = l_Lean_Syntax_node3(v___x_256_, v___x_257_, v___x_260_, v___x_260_, v___x_261_);
v___x_263_ = lean_array_push(v_b_247_, v___x_262_);
v_as_x27_246_ = v_tail_252_;
v_b_247_ = v___x_263_;
goto _start;
}
else
{
uint8_t v_tag_250_; 
v_tag_250_ = 0;
struct lean_results_1 _res = {v_b_247_, v_tag_250_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___boxed(lean_object* v___x_266_, lean_object* v_as_x27_267_, lean_object* v_b_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
lean_object* v_res_271_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg(v___x_266_, v_as_x27_267_, v_b_268_, v___y_269_);
v_res_271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_271_, 0, _res.v0);
}
lean_dec_ref(v___y_269_);
lean_dec(v_as_x27_267_);
lean_dec(v___x_266_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__5(lean_object* v_x_272_){
_start:
{
if (!lean_is_scalar(v_x_272_))
{
lean_object* v_head_274_; lean_object* v_tail_275_; lean_object* v_fst_276_; uint8_t v___x_277_; 
v_head_274_ = lean_ctor_get(v_x_272_, 0);
v_tail_275_ = lean_ctor_get(v_x_272_, 1);
v_fst_276_ = lean_ctor_get(v_head_274_, 0);
v___x_277_ = l_Lean_isPrivateName(v_fst_276_);
if (v___x_277_ == 0)
{
v_x_272_ = v_tail_275_;
goto _start;
}
else
{
lean_object* v___x_279_; 
lean_inc(v_head_274_);
v___x_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_279_, 0, v_head_274_);
return v___x_279_;
}
}
else
{
lean_object* v___x_273_; 
v___x_273_ = lean_box(0);
return v___x_273_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__5___boxed(lean_object* v_x_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__5(v_x_280_);
lean_dec(v_x_280_);
return v_res_281_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12(lean_object* v_opts_282_, lean_object* v_opt_283_){
_start:
{
lean_object* v_name_284_; lean_object* v_defValue_285_; lean_object* v_map_286_; lean_object* v___x_287_; 
v_name_284_ = lean_ctor_get(v_opt_283_, 0);
v_defValue_285_ = lean_ctor_get(v_opt_283_, 1);
v_map_286_ = lean_ctor_get(v_opts_282_, 0);
v___x_287_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_286_, v_name_284_);
if (!lean_is_scalar(v___x_287_))
{
lean_object* v_val_289_; 
v_val_289_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_val_289_);
lean_dec_ref_known(v___x_287_, 1);
if (lean_obj_tag(v_val_289_) == 1)
{
uint8_t v_v_290_; 
v_v_290_ = lean_ctor_get_uint8(v_val_289_, 0);
lean_dec_ref_known(v_val_289_, 0);
return v_v_290_;
}
else
{
uint8_t v___x_291_; 
lean_dec(v_val_289_);
v___x_291_ = lean_unbox(v_defValue_285_);
return v___x_291_;
}
}
else
{
uint8_t v___x_288_; 
v___x_288_ = lean_unbox(v_defValue_285_);
return v___x_288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12___boxed(lean_object* v_opts_292_, lean_object* v_opt_293_){
_start:
{
uint8_t v_res_294_; lean_object* v_r_295_; 
v_res_294_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12(v_opts_292_, v_opt_293_);
lean_dec_ref(v_opt_293_);
lean_dec_ref(v_opts_292_);
v_r_295_ = lean_box(v_res_294_);
return v_r_295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg(lean_object* v_opt_296_, lean_object* v___y_297_){
_start:
{
lean_object* v___x_299_; uint8_t v___x_300_; uint8_t v_tag_301_; lean_object* v___x_302_; 
v___x_299_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_297_);
v___x_300_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12(v___x_299_, v_opt_296_);
lean_dec_ref(v___x_299_);
v_tag_301_ = 0;
v___x_302_ = lean_box(v___x_300_);
struct lean_results_1 _res = {v___x_302_, v_tag_301_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg___boxed(lean_object* v_opt_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
lean_object* v_res_306_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg(v_opt_303_, v___y_304_);
v_res_306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_306_, 0, _res.v0);
}
lean_dec_ref(v___y_304_);
lean_dec_ref(v_opt_303_);
return v_res_306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18(lean_object* v_msgData_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v___x_313_; lean_object* v_env_314_; uint8_t v___x_315_; lean_object* v_env_316_; lean_object* v___x_317_; lean_object* v_toCold_318_; lean_object* v_mctx_319_; lean_object* v_lctx_320_; lean_object* v_options_321_; lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v_tag_324_; 
v___x_313_ = lean_st_ref_get(v___y_311_);
v_env_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc_ref(v_env_314_);
lean_dec(v___x_313_);
v___x_315_ = 0;
v_env_316_ = l_Lean_Environment_setRecordingDeps(v_env_314_, v___x_315_);
v___x_317_ = lean_st_ref_get(v___y_309_);
v_toCold_318_ = lean_ctor_get(v___y_310_, 0);
v_mctx_319_ = lean_ctor_get(v___x_317_, 0);
lean_inc_ref(v_mctx_319_);
lean_dec(v___x_317_);
v_lctx_320_ = lean_ctor_get(v___y_308_, 2);
v_options_321_ = lean_ctor_get(v_toCold_318_, 2);
lean_inc_ref(v_options_321_);
lean_inc_ref(v_lctx_320_);
v___x_322_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_322_, 0, v_env_316_);
lean_ctor_set(v___x_322_, 1, v_mctx_319_);
lean_ctor_set(v___x_322_, 2, v_lctx_320_);
lean_ctor_set(v___x_322_, 3, v_options_321_);
v___x_323_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v_msgData_307_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18___boxed(lean_object* v_msgData_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_res_331_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18(v_msgData_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
return v_res_331_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0(uint8_t v_suppressElabErrors_339_, lean_object* v_x_340_){
_start:
{
if (lean_obj_tag(v_x_340_) == 1)
{
lean_object* v_pre_341_; 
v_pre_341_ = lean_ctor_get(v_x_340_, 0);
switch(lean_obj_tag(v_pre_341_))
{
case 1:
{
lean_object* v_pre_342_; 
v_pre_342_ = lean_ctor_get(v_pre_341_, 0);
switch(lean_obj_tag(v_pre_342_))
{
case 0:
{
lean_object* v_str_343_; lean_object* v_str_344_; lean_object* v___x_345_; uint8_t v___x_346_; 
v_str_343_ = lean_ctor_get(v_x_340_, 1);
v_str_344_ = lean_ctor_get(v_pre_341_, 1);
v___x_345_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__0));
v___x_346_ = lean_string_dec_eq(v_str_344_, v___x_345_);
if (v___x_346_ == 0)
{
lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_347_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2));
v___x_348_ = lean_string_dec_eq(v_str_344_, v___x_347_);
if (v___x_348_ == 0)
{
return v___x_348_;
}
else
{
lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_349_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__1));
v___x_350_ = lean_string_dec_eq(v_str_343_, v___x_349_);
if (v___x_350_ == 0)
{
return v___x_350_;
}
else
{
return v_suppressElabErrors_339_;
}
}
}
else
{
lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_351_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__2));
v___x_352_ = lean_string_dec_eq(v_str_343_, v___x_351_);
if (v___x_352_ == 0)
{
return v___x_352_;
}
else
{
return v_suppressElabErrors_339_;
}
}
}
case 1:
{
lean_object* v_pre_353_; 
v_pre_353_ = lean_ctor_get(v_pre_342_, 0);
if (lean_obj_tag(v_pre_353_) == 0)
{
lean_object* v_str_354_; lean_object* v_str_355_; lean_object* v_str_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v_str_354_ = lean_ctor_get(v_x_340_, 1);
v_str_355_ = lean_ctor_get(v_pre_341_, 1);
v_str_356_ = lean_ctor_get(v_pre_342_, 1);
v___x_357_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__3));
v___x_358_ = lean_string_dec_eq(v_str_356_, v___x_357_);
if (v___x_358_ == 0)
{
return v___x_358_;
}
else
{
lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_359_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__4));
v___x_360_ = lean_string_dec_eq(v_str_355_, v___x_359_);
if (v___x_360_ == 0)
{
return v___x_360_;
}
else
{
lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_361_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__5));
v___x_362_ = lean_string_dec_eq(v_str_354_, v___x_361_);
if (v___x_362_ == 0)
{
return v___x_362_;
}
else
{
return v_suppressElabErrors_339_;
}
}
}
}
else
{
uint8_t v___x_363_; 
v___x_363_ = 0;
return v___x_363_;
}
}
default: 
{
uint8_t v___x_364_; 
v___x_364_ = 0;
return v___x_364_;
}
}
}
case 0:
{
lean_object* v_str_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v_str_365_ = lean_ctor_get(v_x_340_, 1);
v___x_366_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___closed__6));
v___x_367_ = lean_string_dec_eq(v_str_365_, v___x_366_);
if (v___x_367_ == 0)
{
return v___x_367_;
}
else
{
return v_suppressElabErrors_339_;
}
}
default: 
{
uint8_t v___x_368_; 
v___x_368_ = 0;
return v___x_368_;
}
}
}
else
{
uint8_t v___x_369_; 
v___x_369_ = 0;
return v___x_369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_370_, lean_object* v_x_371_){
_start:
{
uint8_t v_suppressElabErrors_boxed_372_; uint8_t v_res_373_; lean_object* v_r_374_; 
v_suppressElabErrors_boxed_372_ = lean_unbox(v_suppressElabErrors_370_);
v_res_373_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0(v_suppressElabErrors_boxed_372_, v_x_371_);
lean_dec(v_x_371_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg(lean_object* v_ref_376_, lean_object* v_msgData_377_, uint8_t v_severity_378_, uint8_t v_isSilent_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v___y_386_; lean_object* v___y_387_; uint8_t v___y_388_; lean_object* v___y_389_; lean_object* v___y_390_; lean_object* v___y_391_; uint8_t v___y_392_; lean_object* v_toCold_393_; lean_object* v___y_394_; lean_object* v___y_423_; lean_object* v___y_424_; lean_object* v___y_425_; lean_object* v___y_426_; uint8_t v___y_427_; uint8_t v___y_428_; uint8_t v___y_429_; lean_object* v___y_430_; lean_object* v___y_444_; lean_object* v___y_445_; uint8_t v___y_446_; lean_object* v___y_447_; uint8_t v___y_448_; uint8_t v___y_449_; lean_object* v___y_450_; uint8_t v___y_454_; uint8_t v___y_455_; uint8_t v___x_465_; uint8_t v___y_467_; uint8_t v___x_473_; 
v___x_465_ = 2;
v___x_473_ = l_Lean_instBEqMessageSeverity_beq(v_severity_378_, v___x_465_);
if (v___x_473_ == 0)
{
v___y_467_ = v___x_473_;
goto v___jp_466_;
}
else
{
uint8_t v___x_474_; 
lean_inc_ref(v_msgData_377_);
v___x_474_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_377_);
if (v___x_474_ == 0)
{
v___y_467_ = v___x_474_;
goto v___jp_466_;
}
else
{
lean_object* v___x_475_; uint8_t v_tag_476_; 
lean_dec_ref(v_msgData_377_);
v___x_475_ = lean_box(0);
v_tag_476_ = 0;
struct lean_results_1 _res = {v___x_475_, v_tag_476_};
return _res;
}
}
v___jp_385_:
{
lean_object* v_currNamespace_395_; lean_object* v_openDecls_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v_env_401_; lean_object* v_nextMacroScope_402_; lean_object* v_ngen_403_; lean_object* v_auxDeclNGen_404_; lean_object* v_traceState_405_; lean_object* v_cache_406_; lean_object* v_recordedDeps_407_; lean_object* v_messages_408_; lean_object* v_infoState_409_; lean_object* v_snapshotTasks_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_421_; 
v_currNamespace_395_ = lean_ctor_get(v_toCold_393_, 4);
v_openDecls_396_ = lean_ctor_get(v_toCold_393_, 5);
lean_inc(v_openDecls_396_);
lean_inc(v_currNamespace_395_);
v___x_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_397_, 0, v_currNamespace_395_);
lean_ctor_set(v___x_397_, 1, v_openDecls_396_);
v___x_398_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
lean_ctor_set(v___x_398_, 1, v___y_386_);
lean_inc_ref(v___y_387_);
lean_inc_ref(v___y_391_);
v___x_399_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_399_, 0, v___y_391_);
lean_ctor_set(v___x_399_, 1, v___y_390_);
lean_ctor_set(v___x_399_, 2, v___y_389_);
lean_ctor_set(v___x_399_, 3, v___y_387_);
lean_ctor_set(v___x_399_, 4, v___x_398_);
lean_ctor_set_uint8(v___x_399_, sizeof(void*)*5, v___y_388_);
lean_ctor_set_uint8(v___x_399_, sizeof(void*)*5 + 1, v___y_392_);
lean_ctor_set_uint8(v___x_399_, sizeof(void*)*5 + 2, v_isSilent_379_);
v___x_400_ = lean_st_ref_take(v___y_394_);
v_env_401_ = lean_ctor_get(v___x_400_, 0);
v_nextMacroScope_402_ = lean_ctor_get(v___x_400_, 1);
v_ngen_403_ = lean_ctor_get(v___x_400_, 2);
v_auxDeclNGen_404_ = lean_ctor_get(v___x_400_, 3);
v_traceState_405_ = lean_ctor_get(v___x_400_, 4);
v_cache_406_ = lean_ctor_get(v___x_400_, 5);
v_recordedDeps_407_ = lean_ctor_get(v___x_400_, 6);
v_messages_408_ = lean_ctor_get(v___x_400_, 7);
v_infoState_409_ = lean_ctor_get(v___x_400_, 8);
v_snapshotTasks_410_ = lean_ctor_get(v___x_400_, 9);
v_isSharedCheck_421_ = !lean_is_exclusive(v___x_400_);
if (v_isSharedCheck_421_ == 0)
{
v___x_412_ = v___x_400_;
v_isShared_413_ = v_isSharedCheck_421_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_snapshotTasks_410_);
lean_inc(v_infoState_409_);
lean_inc(v_messages_408_);
lean_inc(v_recordedDeps_407_);
lean_inc(v_cache_406_);
lean_inc(v_traceState_405_);
lean_inc(v_auxDeclNGen_404_);
lean_inc(v_ngen_403_);
lean_inc(v_nextMacroScope_402_);
lean_inc(v_env_401_);
lean_dec(v___x_400_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_421_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_417_; 
v___x_414_ = lean_box(0);
v___x_415_ = l_Lean_MessageLog_add(v___x_399_, v_messages_408_);
if (v_isShared_413_ == 0)
{
lean_ctor_set(v___x_412_, 7, v___x_415_);
v___x_417_ = v___x_412_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_env_401_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_nextMacroScope_402_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_ngen_403_);
lean_ctor_set(v_reuseFailAlloc_420_, 3, v_auxDeclNGen_404_);
lean_ctor_set(v_reuseFailAlloc_420_, 4, v_traceState_405_);
lean_ctor_set(v_reuseFailAlloc_420_, 5, v_cache_406_);
lean_ctor_set(v_reuseFailAlloc_420_, 6, v_recordedDeps_407_);
lean_ctor_set(v_reuseFailAlloc_420_, 7, v___x_415_);
lean_ctor_set(v_reuseFailAlloc_420_, 8, v_infoState_409_);
lean_ctor_set(v_reuseFailAlloc_420_, 9, v_snapshotTasks_410_);
v___x_417_ = v_reuseFailAlloc_420_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_418_; uint8_t v_tag_419_; 
v___x_418_ = lean_st_ref_put(v___y_394_, v___x_417_);
v_tag_419_ = 0;
struct lean_results_1 _res = {v___x_414_, v_tag_419_};
return _res;
}
}
}
v___jp_422_:
{
lean_object* v_fileName_431_; lean_object* v_fileMap_432_; lean_object* v___x_433_; lean_object* v___y_434_; uint8_t v___y_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v_fileName_431_ = lean_ctor_get(v___y_425_, 0);
v_fileMap_432_ = lean_ctor_get(v___y_425_, 1);
v___x_433_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_377_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18(v___x_433_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_432_, 2);
v___x_436_ = l_Lean_FileMap_toPosition(v_fileMap_432_, v___y_426_);
lean_dec(v___y_426_);
v___x_437_ = l_Lean_FileMap_toPosition(v_fileMap_432_, v___y_430_);
lean_dec(v___y_430_);
v___x_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
v___x_439_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___closed__0));
if (v___y_428_ == 0)
{
lean_dec_ref(v___y_423_);
v___y_386_ = v___y_434_;
v___y_387_ = v___x_439_;
v___y_388_ = v___y_427_;
v___y_389_ = v___x_438_;
v___y_390_ = v___x_436_;
v___y_391_ = v_fileName_431_;
v___y_392_ = v___y_429_;
v_toCold_393_ = v___y_424_;
v___y_394_ = v___y_383_;
goto v___jp_385_;
}
else
{
uint8_t v___x_440_; 
lean_inc(v___y_434_);
v___x_440_ = l_Lean_MessageData_hasTag(v___y_423_, v___y_434_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; uint8_t v_tag_442_; 
lean_dec_ref_known(v___x_438_, 1);
lean_dec_ref(v___x_436_);
lean_dec(v___y_434_);
v___x_441_ = lean_box(0);
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
else
{
v___y_386_ = v___y_434_;
v___y_387_ = v___x_439_;
v___y_388_ = v___y_427_;
v___y_389_ = v___x_438_;
v___y_390_ = v___x_436_;
v___y_391_ = v_fileName_431_;
v___y_392_ = v___y_429_;
v_toCold_393_ = v___y_424_;
v___y_394_ = v___y_383_;
goto v___jp_385_;
}
}
}
v___jp_443_:
{
lean_object* v___x_451_; 
v___x_451_ = l_Lean_Syntax_getTailPos_x3f(v___y_447_, v___y_448_);
lean_dec(v___y_447_);
if (!lean_is_scalar(v___x_451_))
{
lean_object* v_val_452_; 
v_val_452_ = lean_ctor_get(v___x_451_, 0);
lean_inc(v_val_452_);
lean_dec_ref_known(v___x_451_, 1);
v___y_423_ = v___y_444_;
v___y_424_ = v___y_445_;
v___y_425_ = v___y_445_;
v___y_426_ = v___y_450_;
v___y_427_ = v___y_448_;
v___y_428_ = v___y_446_;
v___y_429_ = v___y_449_;
v___y_430_ = v_val_452_;
goto v___jp_422_;
}
else
{
lean_inc(v___y_450_);
v___y_423_ = v___y_444_;
v___y_424_ = v___y_445_;
v___y_425_ = v___y_445_;
v___y_426_ = v___y_450_;
v___y_427_ = v___y_448_;
v___y_428_ = v___y_446_;
v___y_429_ = v___y_449_;
v___y_430_ = v___y_450_;
goto v___jp_422_;
}
}
v___jp_453_:
{
lean_object* v_toCold_456_; lean_object* v_ref_457_; uint8_t v_suppressElabErrors_458_; lean_object* v___x_459_; lean_object* v___f_460_; lean_object* v_ref_461_; lean_object* v___x_462_; 
v_toCold_456_ = lean_ctor_get(v___y_382_, 0);
v_ref_457_ = lean_ctor_get(v___y_382_, 2);
v_suppressElabErrors_458_ = lean_ctor_get_uint8(v___y_382_, sizeof(void*)*3 + 2);
v___x_459_ = lean_box(v_suppressElabErrors_458_);
v___f_460_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_460_, 0, v___x_459_);
v_ref_461_ = l_Lean_replaceRef(v_ref_376_, v_ref_457_);
v___x_462_ = l_Lean_Syntax_getPos_x3f(v_ref_461_, v___y_454_);
if (!lean_is_scalar(v___x_462_))
{
lean_object* v_val_464_; 
v_val_464_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_val_464_);
lean_dec_ref_known(v___x_462_, 1);
v___y_444_ = v___f_460_;
v___y_445_ = v_toCold_456_;
v___y_446_ = v_suppressElabErrors_458_;
v___y_447_ = v_ref_461_;
v___y_448_ = v___y_454_;
v___y_449_ = v___y_455_;
v___y_450_ = v_val_464_;
goto v___jp_443_;
}
else
{
lean_object* v___x_463_; 
v___x_463_ = lean_unsigned_to_nat(0u);
v___y_444_ = v___f_460_;
v___y_445_ = v_toCold_456_;
v___y_446_ = v_suppressElabErrors_458_;
v___y_447_ = v_ref_461_;
v___y_448_ = v___y_454_;
v___y_449_ = v___y_455_;
v___y_450_ = v___x_463_;
goto v___jp_443_;
}
}
v___jp_466_:
{
uint8_t v___x_468_; uint8_t v___x_469_; 
v___x_468_ = 1;
v___x_469_ = l_Lean_instBEqMessageSeverity_beq(v_severity_378_, v___x_468_);
if (v___x_469_ == 0)
{
v___y_454_ = v___y_467_;
v___y_455_ = v_severity_378_;
goto v___jp_453_;
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_470_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_382_);
v___x_471_ = l_Lean_warningAsError;
v___x_472_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8_spec__12(v___x_470_, v___x_471_);
lean_dec_ref(v___x_470_);
if (v___x_472_ == 0)
{
v___y_454_ = v___y_467_;
v___y_455_ = v_severity_378_;
goto v___jp_453_;
}
else
{
v___y_454_ = v___y_467_;
v___y_455_ = v___x_465_;
goto v___jp_453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg___boxed(lean_object* v_ref_477_, lean_object* v_msgData_478_, lean_object* v_severity_479_, lean_object* v_isSilent_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
uint8_t v_severity_boxed_486_; uint8_t v_isSilent_boxed_487_; lean_object* v_res_488_; 
v_severity_boxed_486_ = lean_unbox(v_severity_479_);
v_isSilent_boxed_487_ = lean_unbox(v_isSilent_480_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg(v_ref_477_, v_msgData_478_, v_severity_boxed_486_, v_isSilent_boxed_487_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v_ref_477_);
return v_res_488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14(lean_object* v_msgData_489_, uint8_t v_severity_490_, uint8_t v_isSilent_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v_ref_501_; 
v_ref_501_ = lean_ctor_get(v___y_498_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg(v_ref_501_, v_msgData_489_, v_severity_490_, v_isSilent_491_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14___boxed(lean_object* v_msgData_504_, lean_object* v_severity_505_, lean_object* v_isSilent_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
uint8_t v_severity_boxed_516_; uint8_t v_isSilent_boxed_517_; lean_object* v_res_518_; 
v_severity_boxed_516_ = lean_unbox(v_severity_505_);
v_isSilent_boxed_517_ = lean_unbox(v_isSilent_506_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14(v_msgData_504_, v_severity_boxed_516_, v_isSilent_boxed_517_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
v_res_518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_518_, 0, _res.v0);
}
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v___y_507_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9(lean_object* v_msgData_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
uint8_t v___x_529_; uint8_t v___x_530_; 
v___x_529_ = 1;
v___x_530_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14(v_msgData_519_, v___x_529_, v___x_530_, v___y_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9___boxed(lean_object* v_msgData_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9(v_msgData_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
return v_res_543_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__1(void){
_start:
{
lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_545_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__0));
v___x_546_ = l_Lean_stringToMessageData(v___x_545_);
return v___x_546_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__3(void){
_start:
{
lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_548_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__2));
v___x_549_ = l_Lean_stringToMessageData(v___x_548_);
return v___x_549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6(lean_object* v_id_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v___x_560_; lean_object* v_env_561_; lean_object* v___x_562_; lean_object* v___y_563_; uint8_t v___y_564_; uint8_t v_isExporting_568_; 
v___x_560_ = lean_st_ref_get(v___y_558_);
v_env_561_ = lean_ctor_get(v___x_560_, 0);
lean_inc_ref(v_env_561_);
lean_dec(v___x_560_);
v___x_562_ = l_Lean_ResolveName_backward_privateInPublic_warn;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg(v___x_562_, v___y_557_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
v_isExporting_568_ = lean_ctor_get_uint8(v_env_561_, sizeof(void*)*13);
lean_dec_ref(v_env_561_);
if (v_isExporting_568_ == 0)
{
lean_dec(v___y_563_);
lean_dec(v_id_550_);
goto v___jp_565_;
}
else
{
uint8_t v___x_569_; 
v___x_569_ = l_Lean_isPrivateName(v_id_550_);
if (v___x_569_ == 0)
{
lean_dec(v___y_563_);
lean_dec(v_id_550_);
goto v___jp_565_;
}
else
{
uint8_t v___x_570_; 
v___x_570_ = lean_unbox(v___y_563_);
lean_dec(v___y_563_);
if (v___x_570_ == 0)
{
lean_dec(v_id_550_);
goto v___jp_565_;
}
else
{
lean_object* v___x_571_; uint8_t v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_571_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__1);
v___x_572_ = 0;
v___x_573_ = l_Lean_MessageData_ofConstName(v_id_550_, v___x_572_);
v___x_574_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_571_);
lean_ctor_set(v___x_574_, 1, v___x_573_);
v___x_575_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___closed__3);
v___x_576_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_574_);
lean_ctor_set(v___x_576_, 1, v___x_575_);
return l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9(v___x_576_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
}
}
}
v___jp_565_:
{
lean_object* v___x_566_; uint8_t v_tag_567_; 
v___x_566_ = lean_box(0);
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6___boxed(lean_object* v_id_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v_res_589_; 
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6(v_id_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2(lean_object* v_id_590_, uint8_t v_enableLog_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_){
_start:
{
lean_object* v___x_601_; lean_object* v_toCold_602_; lean_object* v_env_603_; lean_object* v_currNamespace_604_; lean_object* v_openDecls_605_; lean_object* v___x_606_; lean_object* v_res_607_; lean_object* v___x_608_; 
v___x_601_ = lean_st_ref_get(v___y_599_);
v_toCold_602_ = lean_ctor_get(v___y_598_, 0);
v_env_603_ = lean_ctor_get(v___x_601_, 0);
lean_inc_ref(v_env_603_);
lean_dec(v___x_601_);
v_currNamespace_604_ = lean_ctor_get(v_toCold_602_, 4);
v_openDecls_605_ = lean_ctor_get(v_toCold_602_, 5);
v___x_606_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_598_);
lean_inc(v_openDecls_605_);
lean_inc(v_currNamespace_604_);
v_res_607_ = l_Lean_ResolveName_resolveGlobalName(v_env_603_, v___x_606_, v_currNamespace_604_, v_openDecls_605_, v_id_590_);
lean_dec_ref(v___x_606_);
lean_dec_ref(v_env_603_);
v___x_608_ = lean_st_ref_get(v___y_599_);
if (v_enableLog_591_ == 0)
{
uint8_t v_tag_609_; 
lean_dec(v___x_608_);
v_tag_609_ = 0;
struct lean_results_1 _res = {v_res_607_, v_tag_609_};
return _res;
}
else
{
lean_object* v_env_610_; uint8_t v_isExporting_611_; 
v_env_610_ = lean_ctor_get(v___x_608_, 0);
lean_inc_ref(v_env_610_);
lean_dec(v___x_608_);
v_isExporting_611_ = lean_ctor_get_uint8(v_env_610_, sizeof(void*)*13);
lean_dec_ref(v_env_610_);
if (v_isExporting_611_ == 0)
{
uint8_t v_tag_612_; 
v_tag_612_ = 0;
struct lean_results_1 _res = {v_res_607_, v_tag_612_};
return _res;
}
else
{
lean_object* v___x_613_; 
v___x_613_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__5(v_res_607_);
if (lean_obj_tag(v___x_613_) == 1)
{
lean_object* v_val_614_; lean_object* v_fst_615_; lean_object* v___y_616_; uint8_t v___y_617_; 
v_val_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_val_614_);
lean_dec_ref_known(v___x_613_, 1);
v_fst_615_ = lean_ctor_get(v_val_614_, 0);
lean_inc(v_fst_615_);
lean_dec(v_val_614_);
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6(v_fst_615_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_);
v___y_616_ = _res.v0;
v___y_617_ = _res.v1;
}
if (v___y_617_ == 0)
{
uint8_t v_tag_618_; 
lean_dec(v___y_616_);
v_tag_618_ = 0;
struct lean_results_1 _res = {v_res_607_, v_tag_618_};
return _res;
}
else
{
uint8_t v_tag_619_; 
lean_dec(v_res_607_);
v_tag_619_ = 1;
struct lean_results_1 _res = {v___y_616_, v_tag_619_};
return _res;
}
}
else
{
uint8_t v_tag_620_; 
lean_dec(v___x_613_);
v_tag_620_ = 0;
struct lean_results_1 _res = {v_res_607_, v_tag_620_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2___boxed(lean_object* v_id_621_, lean_object* v_enableLog_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
uint8_t v_enableLog_boxed_632_; lean_object* v_res_633_; 
v_enableLog_boxed_632_ = lean_unbox(v_enableLog_622_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2(v_id_621_, v_enableLog_boxed_632_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
v_res_633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_633_, 0, _res.v0);
}
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__8(lean_object* v_a_634_, lean_object* v_a_635_){
_start:
{
if (!lean_is_scalar(v_a_634_))
{
lean_object* v_head_637_; lean_object* v_tail_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_649_; 
v_head_637_ = lean_ctor_get(v_a_634_, 0);
v_tail_638_ = lean_ctor_get(v_a_634_, 1);
v_isSharedCheck_649_ = !lean_is_exclusive(v_a_634_);
if (v_isSharedCheck_649_ == 0)
{
v___x_640_ = v_a_634_;
v_isShared_641_ = v_isSharedCheck_649_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_tail_638_);
lean_inc(v_head_637_);
lean_dec(v_a_634_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_649_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v_snd_642_; uint8_t v___x_643_; 
v_snd_642_ = lean_ctor_get(v_head_637_, 1);
v___x_643_ = l_List_isEmpty___redArg(v_snd_642_);
if (v___x_643_ == 0)
{
lean_del_object(v___x_640_);
lean_dec(v_head_637_);
v_a_634_ = v_tail_638_;
goto _start;
}
else
{
lean_object* v___x_646_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 1, v_a_635_);
v___x_646_ = v___x_640_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_head_637_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_a_635_);
v___x_646_ = v_reuseFailAlloc_648_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
v_a_634_ = v_tail_638_;
v_a_635_ = v___x_646_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_636_; 
v___x_636_ = l_List_reverse___redArg(v_a_635_);
return v___x_636_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__9(lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
if (!lean_is_scalar(v_a_650_))
{
lean_object* v_head_653_; lean_object* v_tail_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_663_; 
v_head_653_ = lean_ctor_get(v_a_650_, 0);
v_tail_654_ = lean_ctor_get(v_a_650_, 1);
v_isSharedCheck_663_ = !lean_is_exclusive(v_a_650_);
if (v_isSharedCheck_663_ == 0)
{
v___x_656_ = v_a_650_;
v_isShared_657_ = v_isSharedCheck_663_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_tail_654_);
lean_inc(v_head_653_);
lean_dec(v_a_650_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_663_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v_fst_658_; lean_object* v___x_660_; 
v_fst_658_ = lean_ctor_get(v_head_653_, 0);
lean_inc(v_fst_658_);
lean_dec(v_head_653_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 1, v_a_651_);
lean_ctor_set(v___x_656_, 0, v_fst_658_);
v___x_660_ = v___x_656_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_fst_658_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_a_651_);
v___x_660_ = v_reuseFailAlloc_662_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
v_a_650_ = v_tail_654_;
v_a_651_ = v___x_660_;
goto _start;
}
}
}
else
{
lean_object* v___x_652_; 
v___x_652_ = l_List_reverse___redArg(v_a_651_);
return v___x_652_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg(lean_object* v_msg_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
lean_object* v_ref_670_; lean_object* v___y_671_; uint8_t v___y_672_; lean_object* v___x_673_; uint8_t v_tag_674_; 
v_ref_670_ = lean_ctor_get(v___y_667_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14_spec__18(v_msg_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
lean_inc(v_ref_670_);
v___x_673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_673_, 0, v_ref_670_);
lean_ctor_set(v___x_673_, 1, v___y_671_);
v_tag_674_ = 1;
struct lean_results_1 _res = {v___x_673_, v_tag_674_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg___boxed(lean_object* v_msg_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg(v_msg_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg(lean_object* v_ref_682_, lean_object* v_msg_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
lean_object* v_toCold_693_; lean_object* v_currRecDepth_694_; lean_object* v_ref_695_; uint16_t v_optionFlags_696_; uint8_t v_suppressElabErrors_697_; uint8_t v_checkDeprecated_698_; uint8_t v_isRecordingDeps_699_; lean_object* v_ref_700_; lean_object* v___x_701_; lean_object* v___y_702_; uint8_t v___y_703_; 
v_toCold_693_ = lean_ctor_get(v___y_690_, 0);
v_currRecDepth_694_ = lean_ctor_get(v___y_690_, 1);
v_ref_695_ = lean_ctor_get(v___y_690_, 2);
v_optionFlags_696_ = lean_ctor_get_uint16(v___y_690_, sizeof(void*)*3);
v_suppressElabErrors_697_ = lean_ctor_get_uint8(v___y_690_, sizeof(void*)*3 + 2);
v_checkDeprecated_698_ = lean_ctor_get_uint8(v___y_690_, sizeof(void*)*3 + 3);
v_isRecordingDeps_699_ = lean_ctor_get_uint8(v___y_690_, sizeof(void*)*3 + 4);
v_ref_700_ = l_Lean_replaceRef(v_ref_682_, v_ref_695_);
lean_inc(v_currRecDepth_694_);
lean_inc_ref(v_toCold_693_);
v___x_701_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_701_, 0, v_toCold_693_);
lean_ctor_set(v___x_701_, 1, v_currRecDepth_694_);
lean_ctor_set(v___x_701_, 2, v_ref_700_);
lean_ctor_set_uint16(v___x_701_, sizeof(void*)*3, v_optionFlags_696_);
lean_ctor_set_uint8(v___x_701_, sizeof(void*)*3 + 2, v_suppressElabErrors_697_);
lean_ctor_set_uint8(v___x_701_, sizeof(void*)*3 + 3, v_checkDeprecated_698_);
lean_ctor_set_uint8(v___x_701_, sizeof(void*)*3 + 4, v_isRecordingDeps_699_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg(v_msg_683_, v___y_688_, v___y_689_, v___x_701_, v___y_691_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
lean_dec_ref_known(v___x_701_, 3);
struct lean_results_1 _res = {v___y_702_, v___y_703_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_ref_704_, lean_object* v_msg_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
lean_object* v_res_715_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg(v_ref_704_, v_msg_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
v_res_715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_715_, 0, _res.v0);
}
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v_ref_704_);
return v_res_715_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0(void){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_716_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0);
v___x_718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
return v___x_718_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__2(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_719_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1);
v___x_720_ = lean_unsigned_to_nat(0u);
v___x_721_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_721_, 0, v___x_720_);
lean_ctor_set(v___x_721_, 1, v___x_720_);
lean_ctor_set(v___x_721_, 2, v___x_720_);
lean_ctor_set(v___x_721_, 3, v___x_720_);
lean_ctor_set(v___x_721_, 4, v___x_719_);
lean_ctor_set(v___x_721_, 5, v___x_719_);
lean_ctor_set(v___x_721_, 6, v___x_719_);
lean_ctor_set(v___x_721_, 7, v___x_719_);
lean_ctor_set(v___x_721_, 8, v___x_719_);
lean_ctor_set(v___x_721_, 9, v___x_719_);
lean_ctor_set(v___x_721_, 10, v___x_719_);
return v___x_721_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__3(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_unsigned_to_nat(32u);
v___x_723_ = lean_mk_empty_array_with_capacity(v___x_722_);
v___x_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
return v___x_724_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__4(void){
_start:
{
size_t v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v___x_725_ = ((size_t)5ULL);
v___x_726_ = lean_unsigned_to_nat(0u);
v___x_727_ = lean_unsigned_to_nat(32u);
v___x_728_ = lean_mk_empty_array_with_capacity(v___x_727_);
v___x_729_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__3);
v___x_730_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v___x_728_);
lean_ctor_set(v___x_730_, 2, v___x_726_);
lean_ctor_set(v___x_730_, 3, v___x_726_);
lean_ctor_set_usize(v___x_730_, 4, v___x_725_);
return v___x_730_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__5(void){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_731_ = lean_box(1);
v___x_732_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__4);
v___x_733_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__1);
v___x_734_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v___x_732_);
lean_ctor_set(v___x_734_, 2, v___x_731_);
return v___x_734_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__6));
v___x_737_ = l_Lean_stringToMessageData(v___x_736_);
return v___x_737_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__9(void){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__8));
v___x_740_ = l_Lean_stringToMessageData(v___x_739_);
return v___x_740_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__11(void){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_742_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__10));
v___x_743_ = l_Lean_stringToMessageData(v___x_742_);
return v___x_743_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__13(void){
_start:
{
lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_745_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__12));
v___x_746_ = l_Lean_stringToMessageData(v___x_745_);
return v___x_746_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__15(void){
_start:
{
lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_748_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__14));
v___x_749_ = l_Lean_stringToMessageData(v___x_748_);
return v___x_749_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__17(void){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_751_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__16));
v___x_752_ = l_Lean_stringToMessageData(v___x_751_);
return v___x_752_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__19(void){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__18));
v___x_755_ = l_Lean_stringToMessageData(v___x_754_);
return v___x_755_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__21(void){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_757_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__20));
v___x_758_ = l_Lean_stringToMessageData(v___x_757_);
return v___x_758_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__23(void){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_760_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__22));
v___x_761_ = l_Lean_stringToMessageData(v___x_760_);
return v___x_761_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__25(void){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__24));
v___x_764_ = l_Lean_stringToMessageData(v___x_763_);
return v___x_764_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__27(void){
_start:
{
lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_766_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__26));
v___x_767_ = l_Lean_stringToMessageData(v___x_766_);
return v___x_767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg(lean_object* v_msg_768_, lean_object* v_declHint_769_, lean_object* v___y_770_){
_start:
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v_env_774_; uint8_t v___x_775_; 
v___x_772_ = lean_box(0);
v___x_773_ = lean_st_ref_get(v___y_770_);
v_env_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc_ref(v_env_774_);
lean_dec(v___x_773_);
v___x_775_ = l_Lean_Name_isAnonymous(v_declHint_769_);
if (v___x_775_ == 0)
{
uint8_t v_isExporting_776_; 
v_isExporting_776_ = lean_ctor_get_uint8(v_env_774_, sizeof(void*)*13);
if (v_isExporting_776_ == 0)
{
uint8_t v_tag_777_; 
lean_dec_ref(v_env_774_);
lean_dec(v_declHint_769_);
v_tag_777_ = 0;
struct lean_results_1 _res = {v_msg_768_, v_tag_777_};
return _res;
}
else
{
lean_object* v___x_778_; uint8_t v___x_779_; 
lean_inc_ref(v_env_774_);
v___x_778_ = l_Lean_Environment_setExporting(v_env_774_, v___x_775_);
v___x_779_ = l_Lean_Environment_contains(v___x_778_, v_declHint_769_, v_isExporting_776_);
if (v___x_779_ == 0)
{
uint8_t v_tag_780_; 
lean_dec_ref(v___x_778_);
lean_dec_ref(v_env_774_);
lean_dec(v_declHint_769_);
v_tag_780_ = 0;
struct lean_results_1 _res = {v_msg_768_, v_tag_780_};
return _res;
}
else
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v_c_786_; lean_object* v___x_787_; 
v___x_781_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__2);
v___x_782_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__5);
v___x_783_ = l_Lean_Options_empty;
lean_inc_ref(v___x_778_);
v___x_784_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_784_, 0, v___x_778_);
lean_ctor_set(v___x_784_, 1, v___x_781_);
lean_ctor_set(v___x_784_, 2, v___x_782_);
lean_ctor_set(v___x_784_, 3, v___x_783_);
lean_inc(v_declHint_769_);
v___x_785_ = l_Lean_MessageData_ofConstName(v_declHint_769_, v___x_775_);
v_c_786_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_786_, 0, v___x_784_);
lean_ctor_set(v_c_786_, 1, v___x_785_);
v___x_787_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_778_, v_declHint_769_);
lean_dec_ref(v___x_778_);
if (!lean_is_scalar(v___x_787_))
{
lean_object* v_val_795_; lean_object* v___x_796_; lean_object* v_modules_797_; lean_object* v_moduleNames_798_; lean_object* v_mod_799_; uint8_t v___x_812_; 
v_val_795_ = lean_ctor_get(v___x_787_, 0);
lean_inc(v_val_795_);
lean_dec_ref_known(v___x_787_, 1);
v___x_796_ = l_Lean_Environment_header(v_env_774_);
lean_dec_ref(v_env_774_);
v_modules_797_ = lean_ctor_get(v___x_796_, 3);
lean_inc_ref(v_modules_797_);
v_moduleNames_798_ = lean_ctor_get(v___x_796_, 4);
lean_inc_ref(v_moduleNames_798_);
lean_dec_ref(v___x_796_);
v_mod_799_ = lean_array_get(v___x_772_, v_moduleNames_798_, v_val_795_);
lean_dec_ref(v_moduleNames_798_);
v___x_812_ = l_Lean_isPrivateName(v_declHint_769_);
lean_dec(v_declHint_769_);
if (v___x_812_ == 0)
{
lean_object* v___x_813_; uint8_t v___x_814_; 
v___x_813_ = lean_array_get_size(v_modules_797_);
v___x_814_ = lean_nat_dec_lt(v_val_795_, v___x_813_);
if (v___x_814_ == 0)
{
lean_dec_ref(v_modules_797_);
lean_dec(v_val_795_);
goto v___jp_800_;
}
else
{
lean_object* v___x_815_; lean_object* v_toImport_816_; uint8_t v_isExported_817_; 
v___x_815_ = lean_array_fget(v_modules_797_, v_val_795_);
lean_dec(v_val_795_);
lean_dec_ref(v_modules_797_);
v_toImport_816_ = lean_ctor_get(v___x_815_, 0);
lean_inc_ref(v_toImport_816_);
lean_dec(v___x_815_);
v_isExported_817_ = lean_ctor_get_uint8(v_toImport_816_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_816_);
if (v_isExported_817_ == 0)
{
goto v___jp_800_;
}
else
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; uint8_t v_tag_831_; 
v___x_818_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__17);
v___x_819_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v_c_786_);
v___x_820_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__19);
v___x_821_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_821_, 0, v___x_819_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
v___x_822_ = l_Lean_MessageData_ofName(v_mod_799_);
lean_inc_ref(v___x_822_);
v___x_823_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_821_);
lean_ctor_set(v___x_823_, 1, v___x_822_);
v___x_824_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__21);
v___x_825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_823_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v___x_826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
lean_ctor_set(v___x_826_, 1, v___x_822_);
v___x_827_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__23);
v___x_828_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_826_);
lean_ctor_set(v___x_828_, 1, v___x_827_);
v___x_829_ = l_Lean_MessageData_note(v___x_828_);
v___x_830_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_830_, 0, v_msg_768_);
lean_ctor_set(v___x_830_, 1, v___x_829_);
v_tag_831_ = 0;
struct lean_results_1 _res = {v___x_830_, v_tag_831_};
return _res;
}
}
}
else
{
lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v_tag_842_; 
lean_dec_ref(v_modules_797_);
lean_dec(v_val_795_);
v___x_832_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7);
v___x_833_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v_c_786_);
v___x_834_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__25);
v___x_835_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_833_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
v___x_836_ = l_Lean_MessageData_ofName(v_mod_799_);
v___x_837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_835_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
v___x_838_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__27);
v___x_839_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_837_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = l_Lean_MessageData_note(v___x_839_);
v___x_841_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_841_, 0, v_msg_768_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
v_tag_842_ = 0;
struct lean_results_1 _res = {v___x_841_, v_tag_842_};
return _res;
}
v___jp_800_:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; uint8_t v_tag_811_; 
v___x_801_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__11);
v___x_802_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_801_);
lean_ctor_set(v___x_802_, 1, v_c_786_);
v___x_803_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__13);
v___x_804_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_802_);
lean_ctor_set(v___x_804_, 1, v___x_803_);
v___x_805_ = l_Lean_MessageData_ofName(v_mod_799_);
v___x_806_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_804_);
lean_ctor_set(v___x_806_, 1, v___x_805_);
v___x_807_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__15);
v___x_808_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_806_);
lean_ctor_set(v___x_808_, 1, v___x_807_);
v___x_809_ = l_Lean_MessageData_note(v___x_808_);
v___x_810_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_810_, 0, v_msg_768_);
lean_ctor_set(v___x_810_, 1, v___x_809_);
v_tag_811_ = 0;
struct lean_results_1 _res = {v___x_810_, v_tag_811_};
return _res;
}
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; uint8_t v_tag_794_; 
lean_dec_ref(v_env_774_);
lean_dec(v_declHint_769_);
v___x_788_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__7);
v___x_789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v_c_786_);
v___x_790_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__9);
v___x_791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_791_, 0, v___x_789_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = l_Lean_MessageData_note(v___x_791_);
v___x_793_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_793_, 0, v_msg_768_);
lean_ctor_set(v___x_793_, 1, v___x_792_);
v_tag_794_ = 0;
struct lean_results_1 _res = {v___x_793_, v_tag_794_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_843_; 
lean_dec_ref(v_env_774_);
lean_dec(v_declHint_769_);
v_tag_843_ = 0;
struct lean_results_1 _res = {v_msg_768_, v_tag_843_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___boxed(lean_object* v_msg_844_, lean_object* v_declHint_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg(v_msg_844_, v_declHint_845_, v___y_846_);
v_res_848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_848_, 0, _res.v0);
}
lean_dec(v___y_846_);
return v_res_848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19(lean_object* v_msg_849_, lean_object* v_declHint_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v___y_860_; uint8_t v___y_861_; lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v_tag_864_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg(v_msg_849_, v_declHint_850_, v___y_858_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
v___x_862_ = l_Lean_unknownIdentifierMessageTag;
v___x_863_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
lean_ctor_set(v___x_863_, 1, v___y_860_);
v_tag_864_ = 0;
struct lean_results_1 _res = {v___x_863_, v_tag_864_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19___boxed(lean_object* v_msg_865_, lean_object* v_declHint_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19(v_msg_865_, v_declHint_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
return v_res_876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg(lean_object* v_ref_877_, lean_object* v_msg_878_, lean_object* v_declHint_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v___y_889_; uint8_t v___y_890_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19(v_msg_878_, v_declHint_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
v___y_889_ = _res.v0;
v___y_890_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg(v_ref_877_, v___y_889_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg___boxed(lean_object* v_ref_893_, lean_object* v_msg_894_, lean_object* v_declHint_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_){
_start:
{
lean_object* v_res_905_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg(v_ref_893_, v_msg_894_, v_declHint_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec(v_ref_893_);
return v_res_905_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_907_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__0));
v___x_908_ = l_Lean_stringToMessageData(v___x_907_);
return v___x_908_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_910_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__2));
v___x_911_ = l_Lean_stringToMessageData(v___x_910_);
return v___x_911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg(lean_object* v_ref_912_, lean_object* v_constName_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v___x_923_; uint8_t v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_923_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__1);
v___x_924_ = 0;
lean_inc(v_constName_913_);
v___x_925_ = l_Lean_MessageData_ofConstName(v_constName_913_, v___x_924_);
v___x_926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_923_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___closed__3);
v___x_928_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_926_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg(v_ref_912_, v___x_928_, v_constName_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg___boxed(lean_object* v_ref_931_, lean_object* v_constName_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_){
_start:
{
lean_object* v_res_942_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg(v_ref_931_, v_constName_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v___y_940_);
lean_dec_ref(v___y_939_);
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_ref_931_);
return v_res_942_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3(lean_object* v_n_943_, lean_object* v_cs_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
lean_object* v___x_954_; lean_object* v_cs_955_; uint8_t v___x_959_; 
v___x_954_ = lean_box(0);
v_cs_955_ = l_List_filterTR_loop___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__8(v_cs_944_, v___x_954_);
v___x_959_ = l_List_isEmpty___redArg(v_cs_955_);
if (v___x_959_ == 0)
{
lean_dec(v_n_943_);
goto v___jp_956_;
}
else
{
lean_object* v_ref_960_; lean_object* v___y_961_; uint8_t v___y_962_; uint8_t v_tag_963_; 
lean_dec(v_cs_955_);
v_ref_960_ = lean_ctor_get(v___y_951_, 2);
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg(v_ref_960_, v_n_943_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
v_tag_963_ = 1;
struct lean_results_1 _res = {v___y_961_, v_tag_963_};
return _res;
}
v___jp_956_:
{
lean_object* v___x_957_; uint8_t v_tag_958_; 
v___x_957_ = l_List_mapTR_loop___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__9(v_cs_955_, v___x_954_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3___boxed(lean_object* v_n_964_, lean_object* v_cs_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
lean_object* v_res_975_; 
{
struct lean_results_1 _res = l_Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3(v_n_964_, v_cs_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
v_res_975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_975_, 0, _res.v0);
}
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
return v_res_975_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1(lean_object* v_n_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
uint8_t v___x_986_; lean_object* v___y_987_; uint8_t v___y_988_; 
v___x_986_ = 1;
lean_inc(v_n_976_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2(v_n_976_, v___x_986_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
return l_Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3(v_n_976_, v___y_987_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
}
else
{
uint8_t v_tag_991_; 
lean_dec(v_n_976_);
v_tag_991_ = 1;
struct lean_results_1 _res = {v___y_987_, v_tag_991_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1___boxed(lean_object* v_n_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v_res_1002_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1(v_n_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v_res_1002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1002_, 0, _res.v0);
}
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__5(lean_object* v_a_1003_, lean_object* v_a_1004_){
_start:
{
if (!lean_is_scalar(v_a_1003_))
{
lean_object* v_head_1006_; 
v_head_1006_ = lean_ctor_get(v_a_1003_, 0);
if (lean_obj_tag(v_head_1006_) == 1)
{
lean_object* v_fields_1007_; 
v_fields_1007_ = lean_ctor_get(v_head_1006_, 1);
if (lean_obj_tag(v_fields_1007_) == 0)
{
lean_object* v_tail_1008_; lean_object* v_n_1009_; lean_object* v___x_1010_; 
lean_inc_ref(v_head_1006_);
v_tail_1008_ = lean_ctor_get(v_a_1003_, 1);
lean_inc(v_tail_1008_);
lean_dec_ref_known(v_a_1003_, 2);
v_n_1009_ = lean_ctor_get(v_head_1006_, 0);
lean_inc(v_n_1009_);
lean_dec_ref_known(v_head_1006_, 2);
v___x_1010_ = lean_array_push(v_a_1004_, v_n_1009_);
v_a_1003_ = v_tail_1008_;
v_a_1004_ = v___x_1010_;
goto _start;
}
else
{
lean_object* v_tail_1012_; 
v_tail_1012_ = lean_ctor_get(v_a_1003_, 1);
lean_inc(v_tail_1012_);
lean_dec_ref_known(v_a_1003_, 2);
v_a_1003_ = v_tail_1012_;
goto _start;
}
}
else
{
lean_object* v_tail_1014_; 
v_tail_1014_ = lean_ctor_get(v_a_1003_, 1);
lean_inc(v_tail_1014_);
lean_dec_ref_known(v_a_1003_, 2);
v_a_1003_ = v_tail_1014_;
goto _start;
}
}
else
{
lean_object* v___x_1005_; 
v___x_1005_ = lean_array_to_list(v_a_1004_);
return v___x_1005_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2(lean_object* v_stx_1023_, lean_object* v_k_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_){
_start:
{
if (lean_obj_tag(v_stx_1023_) == 3)
{
lean_object* v_val_1034_; lean_object* v_preresolved_1035_; lean_object* v___x_1036_; lean_object* v_pre_1037_; uint8_t v___x_1038_; 
v_val_1034_ = lean_ctor_get(v_stx_1023_, 2);
lean_inc(v_val_1034_);
v_preresolved_1035_ = lean_ctor_get(v_stx_1023_, 3);
v___x_1036_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__0));
lean_inc(v_preresolved_1035_);
v_pre_1037_ = l_List_filterMapTR_go___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__5(v_preresolved_1035_, v___x_1036_);
v___x_1038_ = l_List_isEmpty___redArg(v_pre_1037_);
if (v___x_1038_ == 0)
{
uint8_t v_tag_1039_; 
lean_dec_ref_known(v_stx_1023_, 4);
lean_dec(v_val_1034_);
lean_dec_ref(v_k_1024_);
v_tag_1039_ = 0;
struct lean_results_1 _res = {v_pre_1037_, v_tag_1039_};
return _res;
}
else
{
lean_object* v_toCold_1040_; lean_object* v_currRecDepth_1041_; lean_object* v_ref_1042_; uint16_t v_optionFlags_1043_; uint8_t v_suppressElabErrors_1044_; uint8_t v_checkDeprecated_1045_; uint8_t v_isRecordingDeps_1046_; lean_object* v_ref_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
lean_dec(v_pre_1037_);
v_toCold_1040_ = lean_ctor_get(v___y_1031_, 0);
v_currRecDepth_1041_ = lean_ctor_get(v___y_1031_, 1);
v_ref_1042_ = lean_ctor_get(v___y_1031_, 2);
v_optionFlags_1043_ = lean_ctor_get_uint16(v___y_1031_, sizeof(void*)*3);
v_suppressElabErrors_1044_ = lean_ctor_get_uint8(v___y_1031_, sizeof(void*)*3 + 2);
v_checkDeprecated_1045_ = lean_ctor_get_uint8(v___y_1031_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1046_ = lean_ctor_get_uint8(v___y_1031_, sizeof(void*)*3 + 4);
v_ref_1047_ = l_Lean_replaceRef(v_stx_1023_, v_ref_1042_);
lean_dec_ref_known(v_stx_1023_, 4);
lean_inc(v_currRecDepth_1041_);
lean_inc_ref(v_toCold_1040_);
v___x_1048_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1048_, 0, v_toCold_1040_);
lean_ctor_set(v___x_1048_, 1, v_currRecDepth_1041_);
lean_ctor_set(v___x_1048_, 2, v_ref_1047_);
lean_ctor_set_uint16(v___x_1048_, sizeof(void*)*3, v_optionFlags_1043_);
lean_ctor_set_uint8(v___x_1048_, sizeof(void*)*3 + 2, v_suppressElabErrors_1044_);
lean_ctor_set_uint8(v___x_1048_, sizeof(void*)*3 + 3, v_checkDeprecated_1045_);
lean_ctor_set_uint8(v___x_1048_, sizeof(void*)*3 + 4, v_isRecordingDeps_1046_);
lean_inc(v___y_1032_);
lean_inc(v___y_1030_);
lean_inc_ref(v___y_1029_);
lean_inc(v___y_1028_);
lean_inc_ref(v___y_1027_);
lean_inc(v___y_1026_);
lean_inc_ref(v___y_1025_);
v___x_1049_ = lean_apply_10(v_k_1024_, v_val_1034_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___x_1048_, v___y_1032_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1049_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1049_);
lean_dec_ref(v___x_1049_);
return _res;
}
}
else
{
lean_object* v___x_1050_; lean_object* v___y_1051_; uint8_t v___y_1052_; 
lean_dec_ref(v_k_1024_);
v___x_1050_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___closed__3));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg(v_stx_1023_, v___x_1050_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
lean_dec(v_stx_1023_);
struct lean_results_1 _res = {v___y_1051_, v___y_1052_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2___boxed(lean_object* v_stx_1053_, lean_object* v_k_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2(v_stx_1053_, v_k_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1(lean_object* v_stx_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v___x_1076_; 
v___x_1076_ = ((lean_object*)(l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1___closed__0));
return l_Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2(v_stx_1066_, v___x_1076_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1___boxed(lean_object* v_stx_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_){
_start:
{
lean_object* v_res_1089_; 
{
struct lean_results_1 _res = l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1(v_stx_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_);
v_res_1089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1089_, 0, _res.v0);
}
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
return v_res_1089_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__3(lean_object* v_as_1090_, size_t v_sz_1091_, size_t v_i_1092_, lean_object* v_b_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
uint8_t v___x_1103_; 
v___x_1103_ = lean_usize_dec_lt(v_i_1092_, v_sz_1091_);
if (v___x_1103_ == 0)
{
uint8_t v_tag_1104_; 
v_tag_1104_ = 0;
struct lean_results_1 _res = {v_b_1093_, v_tag_1104_};
return _res;
}
else
{
lean_object* v_a_1105_; lean_object* v_name_1106_; lean_object* v___x_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v_a_1105_ = lean_array_uget_borrowed(v_as_1090_, v_i_1092_);
v_name_1106_ = lean_ctor_get(v_a_1105_, 0);
lean_inc(v_name_1106_);
v___x_1107_ = l_Lean_mkIdent(v_name_1106_);
lean_inc(v___x_1107_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1(v___x_1107_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
lean_object* v___y_1110_; uint8_t v___y_1111_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg(v___x_1107_, v___y_1108_, v_b_1093_, v___y_1100_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
lean_dec(v___y_1108_);
lean_dec(v___x_1107_);
if (v___y_1111_ == 0)
{
size_t v___x_1112_; size_t v___x_1113_; 
v___x_1112_ = ((size_t)1ULL);
v___x_1113_ = lean_usize_add(v_i_1092_, v___x_1112_);
v_i_1092_ = v___x_1113_;
v_b_1093_ = v___y_1110_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1110_, v___y_1111_};
return _res;
}
}
else
{
uint8_t v_tag_1116_; 
lean_dec(v___x_1107_);
lean_dec_ref(v_b_1093_);
v_tag_1116_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1116_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__3___boxed(lean_object* v_as_1117_, lean_object* v_sz_1118_, lean_object* v_i_1119_, lean_object* v_b_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
size_t v_sz_boxed_1130_; size_t v_i_boxed_1131_; lean_object* v_res_1132_; 
v_sz_boxed_1130_ = lean_unbox_usize(v_sz_1118_);
lean_dec(v_sz_1118_);
v_i_boxed_1131_ = lean_unbox_usize(v_i_1119_);
lean_dec(v_i_1119_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__3(v_as_1117_, v_sz_boxed_1130_, v_i_boxed_1131_, v_b_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
v_res_1132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1132_, 0, _res.v0);
}
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec_ref(v_as_1117_);
return v_res_1132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace___lam__2(uint8_t v___x_1152_, lean_object* v_stx_1153_, uint8_t v___x_1154_, lean_object* v___x_1155_, lean_object* v___x_1156_, lean_object* v___x_1157_, lean_object* v___f_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
if (v___x_1152_ == 0)
{
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_1170_; lean_object* v_tk_1171_; lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1180_; lean_object* v___y_1181_; lean_object* v___y_1182_; lean_object* v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1185_; lean_object* v___y_1216_; lean_object* v___y_1217_; uint8_t v___y_1218_; lean_object* v___y_1219_; lean_object* v_stxForSuggestion_1220_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; uint8_t v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1305_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1311_; uint8_t v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1367_; uint8_t v___y_1368_; lean_object* v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1374_; lean_object* v___y_1375_; lean_object* v___y_1376_; lean_object* v___y_1377_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___y_1413_; lean_object* v___y_1414_; lean_object* v___y_1415_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1430_; lean_object* v___y_1431_; uint8_t v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1436_; lean_object* v___y_1437_; lean_object* v_stxForExecution_1438_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; uint8_t v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v___y_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1489_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1493_; lean_object* v___y_1494_; lean_object* v___y_1495_; lean_object* v___y_1496_; lean_object* v___y_1497_; lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; uint8_t v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1521_; lean_object* v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; uint8_t v___y_1546_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1573_; lean_object* v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1576_; uint8_t v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1587_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___y_1590_; lean_object* v___y_1591_; lean_object* v___y_1592_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1612_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; uint8_t v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v___y_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v_argsArray_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v___y_1685_; lean_object* v___y_1686_; lean_object* v___y_1713_; lean_object* v___y_1714_; lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1718_; uint8_t v___y_1719_; lean_object* v___y_1720_; lean_object* v___y_1721_; lean_object* v___y_1722_; lean_object* v___y_1723_; lean_object* v___y_1724_; lean_object* v___y_1725_; lean_object* v___y_1726_; lean_object* v___y_1727_; lean_object* v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___y_1746_; uint8_t v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1769_; lean_object* v___y_1770_; lean_object* v___y_1771_; lean_object* v___y_1772_; lean_object* v___y_1773_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1777_; lean_object* v___y_1778_; lean_object* v___y_1779_; lean_object* v___y_1780_; lean_object* v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1791_; lean_object* v___y_1792_; lean_object* v___y_1793_; lean_object* v___y_1794_; lean_object* v___y_1795_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1816_; lean_object* v___y_1817_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v_args_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___x_1842_; lean_object* v___y_1844_; lean_object* v___y_1845_; lean_object* v___y_1846_; lean_object* v___y_1847_; lean_object* v_o_1848_; lean_object* v___y_1849_; lean_object* v___y_1850_; lean_object* v___y_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v_bang_1874_; lean_object* v___y_1875_; lean_object* v___y_1876_; lean_object* v___y_1877_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___x_1905_; uint8_t v___x_1906_; 
v___x_1170_ = lean_unsigned_to_nat(0u);
v_tk_1171_ = l_Lean_Syntax_getArg(v_stx_1153_, v___x_1170_);
v___x_1842_ = lean_unsigned_to_nat(1u);
v___x_1905_ = l_Lean_Syntax_getArg(v_stx_1153_, v___x_1842_);
v___x_1906_ = l_Lean_Syntax_isNone(v___x_1905_);
if (v___x_1906_ == 0)
{
uint8_t v___x_1907_; 
lean_inc(v___x_1905_);
v___x_1907_ = l_Lean_Syntax_matchesNull(v___x_1905_, v___x_1842_);
if (v___x_1907_ == 0)
{
lean_dec(v___x_1905_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_bang_1910_; lean_object* v___x_1911_; 
v_bang_1910_ = l_Lean_Syntax_getArg(v___x_1905_, v___x_1170_);
lean_dec(v___x_1905_);
v___x_1911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1911_, 0, v_bang_1910_);
v_bang_1874_ = v___x_1911_;
v___y_1875_ = v___y_1159_;
v___y_1876_ = v___y_1160_;
v___y_1877_ = v___y_1161_;
v___y_1878_ = v___y_1162_;
v___y_1879_ = v___y_1163_;
v___y_1880_ = v___y_1164_;
v___y_1881_ = v___y_1165_;
v___y_1882_ = v___y_1166_;
goto v___jp_1873_;
}
}
else
{
lean_object* v___x_1912_; 
lean_dec(v___x_1905_);
v___x_1912_ = lean_box(0);
v_bang_1874_ = v___x_1912_;
v___y_1875_ = v___y_1159_;
v___y_1876_ = v___y_1160_;
v___y_1877_ = v___y_1161_;
v___y_1878_ = v___y_1162_;
v___y_1879_ = v___y_1163_;
v___y_1880_ = v___y_1164_;
v___y_1881_ = v___y_1165_;
v___y_1882_ = v___y_1166_;
goto v___jp_1873_;
}
v___jp_1172_:
{
lean_object* v___x_1186_; lean_object* v___f_1187_; lean_object* v___y_1188_; uint8_t v___y_1189_; 
v___x_1186_ = lean_box(v___x_1154_);
v___f_1187_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__1___boxed), 15, 5);
lean_closure_set(v___f_1187_, 0, v___y_1173_);
lean_closure_set(v___f_1187_, 1, v___x_1170_);
lean_closure_set(v___f_1187_, 2, v___x_1186_);
lean_closure_set(v___f_1187_, 3, v___y_1185_);
lean_closure_set(v___f_1187_, 4, v___y_1175_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Simp_DischargeWrapper_with___redArg(v___y_1174_, v___f_1187_, v___y_1178_, v___y_1183_, v___y_1182_, v___y_1177_, v___y_1181_, v___y_1184_, v___y_1180_, v___y_1176_);
v___y_1188_ = _res.v0;
v___y_1189_ = _res.v1;
}
lean_dec(v___y_1174_);
if (v___y_1189_ == 0)
{
lean_object* v_usedTheorems_1190_; lean_object* v_diag_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1213_; 
v_usedTheorems_1190_ = lean_ctor_get(v___y_1188_, 0);
v_diag_1191_ = lean_ctor_get(v___y_1188_, 1);
v_isSharedCheck_1213_ = !lean_is_exclusive(v___y_1188_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1193_ = v___y_1188_;
v_isShared_1194_ = v_isSharedCheck_1213_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_diag_1191_);
lean_inc(v_usedTheorems_1190_);
lean_dec(v___y_1188_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1213_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___y_1195_; uint8_t v___y_1196_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpCallStx(v___y_1179_, v_usedTheorems_1190_, v___y_1181_, v___y_1184_, v___y_1180_, v___y_1176_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
lean_dec_ref(v_usedTheorems_1190_);
if (v___y_1196_ == 0)
{
lean_object* v_ref_1197_; lean_object* v___x_1198_; lean_object* v___x_1200_; 
v_ref_1197_ = lean_ctor_get(v___y_1180_, 2);
v___x_1198_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__1));
if (v_isShared_1194_ == 0)
{
lean_ctor_set(v___x_1193_, 1, v___y_1195_);
lean_ctor_set(v___x_1193_, 0, v___x_1198_);
v___x_1200_ = v___x_1193_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1198_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v___y_1195_);
v___x_1200_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; uint8_t v___x_1205_; lean_object* v___x_1206_; lean_object* v___y_1207_; uint8_t v___y_1208_; 
v___x_1201_ = lean_box(0);
v___x_1202_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1200_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
lean_ctor_set(v___x_1202_, 2, v___x_1201_);
lean_ctor_set(v___x_1202_, 3, v___x_1201_);
lean_ctor_set(v___x_1202_, 4, v___x_1201_);
lean_ctor_set(v___x_1202_, 5, v___x_1201_);
lean_inc(v_ref_1197_);
v___x_1203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1203_, 0, v_ref_1197_);
v___x_1204_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__2));
v___x_1205_ = 4;
v___x_1206_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_1171_, v___x_1202_, v___x_1203_, v___x_1204_, v___x_1201_, v___x_1205_, v___x_1206_, v___y_1180_, v___y_1176_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
uint8_t v_tag_1209_; 
lean_dec(v___y_1207_);
v_tag_1209_ = 0;
struct lean_results_1 _res = {v_diag_1191_, v_tag_1209_};
return _res;
}
else
{
uint8_t v_tag_1210_; 
lean_dec_ref(v_diag_1191_);
v_tag_1210_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1210_};
return _res;
}
}
}
else
{
uint8_t v_tag_1212_; 
lean_del_object(v___x_1193_);
lean_dec_ref(v_diag_1191_);
lean_dec(v_tk_1171_);
v_tag_1212_ = 1;
struct lean_results_1 _res = {v___y_1195_, v_tag_1212_};
return _res;
}
}
}
else
{
uint8_t v_tag_1214_; 
lean_dec(v___y_1179_);
lean_dec(v_tk_1171_);
v_tag_1214_ = 1;
struct lean_results_1 _res = {v___y_1188_, v_tag_1214_};
return _res;
}
}
v___jp_1215_:
{
uint8_t v___x_1229_; lean_object* v___x_1230_; lean_object* v___y_1231_; uint8_t v___y_1232_; 
v___x_1229_ = 0;
v___x_1230_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__3));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpContext(v___y_1219_, v___x_1229_, v___y_1218_, v___x_1229_, v___x_1230_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
v___y_1231_ = _res.v0;
v___y_1232_ = _res.v1;
}
lean_dec(v___y_1219_);
if (v___y_1232_ == 0)
{
if (!lean_is_scalar(v___y_1217_))
{
lean_object* v_ctx_1236_; lean_object* v_simprocs_1237_; lean_object* v_dischargeWrapper_1238_; lean_object* v___x_1239_; 
lean_dec_ref_known(v___y_1217_, 1);
v_ctx_1236_ = lean_ctor_get(v___y_1231_, 0);
lean_inc_ref(v_ctx_1236_);
v_simprocs_1237_ = lean_ctor_get(v___y_1231_, 1);
lean_inc_ref(v_simprocs_1237_);
v_dischargeWrapper_1238_ = lean_ctor_get(v___y_1231_, 2);
lean_inc(v_dischargeWrapper_1238_);
lean_dec(v___y_1231_);
v___x_1239_ = l_Lean_Meta_Simp_Context_setAutoUnfold(v_ctx_1236_);
v___y_1173_ = v___y_1216_;
v___y_1174_ = v_dischargeWrapper_1238_;
v___y_1175_ = v_simprocs_1237_;
v___y_1176_ = v___y_1228_;
v___y_1177_ = v___y_1224_;
v___y_1178_ = v___y_1221_;
v___y_1179_ = v_stxForSuggestion_1220_;
v___y_1180_ = v___y_1227_;
v___y_1181_ = v___y_1225_;
v___y_1182_ = v___y_1223_;
v___y_1183_ = v___y_1222_;
v___y_1184_ = v___y_1226_;
v___y_1185_ = v___x_1239_;
goto v___jp_1172_;
}
else
{
lean_object* v_ctx_1233_; lean_object* v_simprocs_1234_; lean_object* v_dischargeWrapper_1235_; 
v_ctx_1233_ = lean_ctor_get(v___y_1231_, 0);
lean_inc_ref(v_ctx_1233_);
v_simprocs_1234_ = lean_ctor_get(v___y_1231_, 1);
lean_inc_ref(v_simprocs_1234_);
v_dischargeWrapper_1235_ = lean_ctor_get(v___y_1231_, 2);
lean_inc(v_dischargeWrapper_1235_);
lean_dec(v___y_1231_);
v___y_1173_ = v___y_1216_;
v___y_1174_ = v_dischargeWrapper_1235_;
v___y_1175_ = v_simprocs_1234_;
v___y_1176_ = v___y_1228_;
v___y_1177_ = v___y_1224_;
v___y_1178_ = v___y_1221_;
v___y_1179_ = v_stxForSuggestion_1220_;
v___y_1180_ = v___y_1227_;
v___y_1181_ = v___y_1225_;
v___y_1182_ = v___y_1223_;
v___y_1183_ = v___y_1222_;
v___y_1184_ = v___y_1226_;
v___y_1185_ = v_ctx_1233_;
goto v___jp_1172_;
}
}
else
{
uint8_t v_tag_1240_; 
lean_dec(v_stxForSuggestion_1220_);
lean_dec(v___y_1217_);
lean_dec(v___y_1216_);
lean_dec(v_tk_1171_);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1231_, v_tag_1240_};
return _res;
}
}
v___jp_1241_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
lean_inc_ref(v___y_1251_);
v___x_1264_ = l_Array_append___redArg(v___y_1251_, v___y_1263_);
lean_dec_ref(v___y_1263_);
lean_inc(v___y_1248_);
lean_inc(v___y_1252_);
v___x_1265_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1265_, 0, v___y_1252_);
lean_ctor_set(v___x_1265_, 1, v___y_1248_);
lean_ctor_set(v___x_1265_, 2, v___x_1264_);
v___x_1266_ = l_Lean_Syntax_node6(v___y_1252_, v___y_1262_, v___y_1244_, v___y_1261_, v___y_1246_, v___y_1255_, v___y_1256_, v___x_1265_);
v___y_1216_ = v___y_1242_;
v___y_1217_ = v___y_1250_;
v___y_1218_ = v___y_1249_;
v___y_1219_ = v___y_1259_;
v_stxForSuggestion_1220_ = v___x_1266_;
v___y_1221_ = v___y_1254_;
v___y_1222_ = v___y_1253_;
v___y_1223_ = v___y_1245_;
v___y_1224_ = v___y_1247_;
v___y_1225_ = v___y_1260_;
v___y_1226_ = v___y_1243_;
v___y_1227_ = v___y_1258_;
v___y_1228_ = v___y_1257_;
goto v___jp_1215_;
}
v___jp_1267_:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
lean_inc_ref_n(v___y_1275_, 2);
v___x_1290_ = l_Array_append___redArg(v___y_1275_, v___y_1289_);
lean_dec_ref(v___y_1289_);
lean_inc_n(v___y_1274_, 3);
lean_inc_n(v___y_1280_, 5);
v___x_1291_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1291_, 0, v___y_1280_);
lean_ctor_set(v___x_1291_, 1, v___y_1274_);
lean_ctor_set(v___x_1291_, 2, v___x_1290_);
v___x_1292_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_1293_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___y_1280_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
v___x_1294_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_1295_ = l_Lean_Syntax_SepArray_ofElems(v___x_1294_, v___y_1279_);
lean_dec_ref(v___y_1279_);
v___x_1296_ = l_Array_append___redArg(v___y_1275_, v___x_1295_);
lean_dec_ref(v___x_1295_);
v___x_1297_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1297_, 0, v___y_1280_);
lean_ctor_set(v___x_1297_, 1, v___y_1274_);
lean_ctor_set(v___x_1297_, 2, v___x_1296_);
v___x_1298_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_1299_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___y_1280_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = l_Lean_Syntax_node3(v___y_1280_, v___y_1274_, v___x_1293_, v___x_1297_, v___x_1299_);
if (lean_obj_tag(v___y_1278_) == 1)
{
lean_object* v_val_1301_; lean_object* v___x_1302_; 
v_val_1301_ = lean_ctor_get(v___y_1278_, 0);
lean_inc(v_val_1301_);
lean_dec_ref_known(v___y_1278_, 1);
v___x_1302_ = l_Array_mkArray1___redArg(v_val_1301_);
v___y_1242_ = v___y_1268_;
v___y_1243_ = v___y_1269_;
v___y_1244_ = v___y_1270_;
v___y_1245_ = v___y_1271_;
v___y_1246_ = v___y_1272_;
v___y_1247_ = v___y_1273_;
v___y_1248_ = v___y_1274_;
v___y_1249_ = v___y_1276_;
v___y_1250_ = v___y_1277_;
v___y_1251_ = v___y_1275_;
v___y_1252_ = v___y_1280_;
v___y_1253_ = v___y_1281_;
v___y_1254_ = v___y_1282_;
v___y_1255_ = v___x_1291_;
v___y_1256_ = v___x_1300_;
v___y_1257_ = v___y_1283_;
v___y_1258_ = v___y_1284_;
v___y_1259_ = v___y_1287_;
v___y_1260_ = v___y_1286_;
v___y_1261_ = v___y_1285_;
v___y_1262_ = v___y_1288_;
v___y_1263_ = v___x_1302_;
goto v___jp_1241_;
}
else
{
lean_object* v___x_1303_; 
lean_dec(v___y_1278_);
v___x_1303_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1242_ = v___y_1268_;
v___y_1243_ = v___y_1269_;
v___y_1244_ = v___y_1270_;
v___y_1245_ = v___y_1271_;
v___y_1246_ = v___y_1272_;
v___y_1247_ = v___y_1273_;
v___y_1248_ = v___y_1274_;
v___y_1249_ = v___y_1276_;
v___y_1250_ = v___y_1277_;
v___y_1251_ = v___y_1275_;
v___y_1252_ = v___y_1280_;
v___y_1253_ = v___y_1281_;
v___y_1254_ = v___y_1282_;
v___y_1255_ = v___x_1291_;
v___y_1256_ = v___x_1300_;
v___y_1257_ = v___y_1283_;
v___y_1258_ = v___y_1284_;
v___y_1259_ = v___y_1287_;
v___y_1260_ = v___y_1286_;
v___y_1261_ = v___y_1285_;
v___y_1262_ = v___y_1288_;
v___y_1263_ = v___x_1303_;
goto v___jp_1241_;
}
}
v___jp_1304_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
lean_inc_ref(v___y_1311_);
v___x_1327_ = l_Array_append___redArg(v___y_1311_, v___y_1326_);
lean_dec_ref(v___y_1326_);
lean_inc(v___y_1310_);
lean_inc(v___y_1317_);
v___x_1328_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1328_, 0, v___y_1317_);
lean_ctor_set(v___x_1328_, 1, v___y_1310_);
lean_ctor_set(v___x_1328_, 2, v___x_1327_);
if (lean_obj_tag(v___y_1316_) == 1)
{
lean_object* v_val_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v_val_1329_ = lean_ctor_get(v___y_1316_, 0);
lean_inc(v_val_1329_);
lean_dec_ref_known(v___y_1316_, 1);
v___x_1330_ = l_Lean_SourceInfo_fromRef(v_val_1329_, v___x_1154_);
lean_dec(v_val_1329_);
v___x_1331_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_1332_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1330_);
lean_ctor_set(v___x_1332_, 1, v___x_1331_);
v___x_1333_ = l_Array_mkArray1___redArg(v___x_1332_);
v___y_1268_ = v___y_1305_;
v___y_1269_ = v___y_1306_;
v___y_1270_ = v___y_1307_;
v___y_1271_ = v___y_1308_;
v___y_1272_ = v___x_1328_;
v___y_1273_ = v___y_1309_;
v___y_1274_ = v___y_1310_;
v___y_1275_ = v___y_1311_;
v___y_1276_ = v___y_1312_;
v___y_1277_ = v___y_1313_;
v___y_1278_ = v___y_1314_;
v___y_1279_ = v___y_1315_;
v___y_1280_ = v___y_1317_;
v___y_1281_ = v___y_1318_;
v___y_1282_ = v___y_1319_;
v___y_1283_ = v___y_1320_;
v___y_1284_ = v___y_1321_;
v___y_1285_ = v___y_1324_;
v___y_1286_ = v___y_1323_;
v___y_1287_ = v___y_1322_;
v___y_1288_ = v___y_1325_;
v___y_1289_ = v___x_1333_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1334_; 
lean_dec(v___y_1316_);
v___x_1334_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1268_ = v___y_1305_;
v___y_1269_ = v___y_1306_;
v___y_1270_ = v___y_1307_;
v___y_1271_ = v___y_1308_;
v___y_1272_ = v___x_1328_;
v___y_1273_ = v___y_1309_;
v___y_1274_ = v___y_1310_;
v___y_1275_ = v___y_1311_;
v___y_1276_ = v___y_1312_;
v___y_1277_ = v___y_1313_;
v___y_1278_ = v___y_1314_;
v___y_1279_ = v___y_1315_;
v___y_1280_ = v___y_1317_;
v___y_1281_ = v___y_1318_;
v___y_1282_ = v___y_1319_;
v___y_1283_ = v___y_1320_;
v___y_1284_ = v___y_1321_;
v___y_1285_ = v___y_1324_;
v___y_1286_ = v___y_1323_;
v___y_1287_ = v___y_1322_;
v___y_1288_ = v___y_1325_;
v___y_1289_ = v___x_1334_;
goto v___jp_1267_;
}
}
v___jp_1335_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
lean_inc_ref(v___y_1351_);
v___x_1358_ = l_Array_append___redArg(v___y_1351_, v___y_1357_);
lean_dec_ref(v___y_1357_);
lean_inc(v___y_1344_);
lean_inc(v___y_1350_);
v___x_1359_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1359_, 0, v___y_1350_);
lean_ctor_set(v___x_1359_, 1, v___y_1344_);
lean_ctor_set(v___x_1359_, 2, v___x_1358_);
v___x_1360_ = l_Lean_Syntax_node6(v___y_1350_, v___y_1338_, v___y_1348_, v___y_1356_, v___y_1346_, v___y_1340_, v___y_1345_, v___x_1359_);
v___y_1216_ = v___y_1336_;
v___y_1217_ = v___y_1343_;
v___y_1218_ = v___y_1342_;
v___y_1219_ = v___y_1354_;
v_stxForSuggestion_1220_ = v___x_1360_;
v___y_1221_ = v___y_1349_;
v___y_1222_ = v___y_1347_;
v___y_1223_ = v___y_1339_;
v___y_1224_ = v___y_1341_;
v___y_1225_ = v___y_1355_;
v___y_1226_ = v___y_1337_;
v___y_1227_ = v___y_1353_;
v___y_1228_ = v___y_1352_;
goto v___jp_1215_;
}
v___jp_1361_:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; 
lean_inc_ref_n(v___y_1377_, 2);
v___x_1384_ = l_Array_append___redArg(v___y_1377_, v___y_1383_);
lean_dec_ref(v___y_1383_);
lean_inc_n(v___y_1367_, 3);
lean_inc_n(v___y_1376_, 5);
v___x_1385_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1385_, 0, v___y_1376_);
lean_ctor_set(v___x_1385_, 1, v___y_1367_);
lean_ctor_set(v___x_1385_, 2, v___x_1384_);
v___x_1386_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_1387_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___y_1376_);
lean_ctor_set(v___x_1387_, 1, v___x_1386_);
v___x_1388_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_1389_ = l_Lean_Syntax_SepArray_ofElems(v___x_1388_, v___y_1371_);
lean_dec_ref(v___y_1371_);
v___x_1390_ = l_Array_append___redArg(v___y_1377_, v___x_1389_);
lean_dec_ref(v___x_1389_);
v___x_1391_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1391_, 0, v___y_1376_);
lean_ctor_set(v___x_1391_, 1, v___y_1367_);
lean_ctor_set(v___x_1391_, 2, v___x_1390_);
v___x_1392_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_1393_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___y_1376_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
v___x_1394_ = l_Lean_Syntax_node3(v___y_1376_, v___y_1367_, v___x_1387_, v___x_1391_, v___x_1393_);
if (lean_obj_tag(v___y_1370_) == 1)
{
lean_object* v_val_1395_; lean_object* v___x_1396_; 
v_val_1395_ = lean_ctor_get(v___y_1370_, 0);
lean_inc(v_val_1395_);
lean_dec_ref_known(v___y_1370_, 1);
v___x_1396_ = l_Array_mkArray1___redArg(v_val_1395_);
v___y_1336_ = v___y_1362_;
v___y_1337_ = v___y_1363_;
v___y_1338_ = v___y_1364_;
v___y_1339_ = v___y_1365_;
v___y_1340_ = v___x_1385_;
v___y_1341_ = v___y_1366_;
v___y_1342_ = v___y_1368_;
v___y_1343_ = v___y_1369_;
v___y_1344_ = v___y_1367_;
v___y_1345_ = v___x_1394_;
v___y_1346_ = v___y_1372_;
v___y_1347_ = v___y_1373_;
v___y_1348_ = v___y_1375_;
v___y_1349_ = v___y_1374_;
v___y_1350_ = v___y_1376_;
v___y_1351_ = v___y_1377_;
v___y_1352_ = v___y_1378_;
v___y_1353_ = v___y_1379_;
v___y_1354_ = v___y_1382_;
v___y_1355_ = v___y_1381_;
v___y_1356_ = v___y_1380_;
v___y_1357_ = v___x_1396_;
goto v___jp_1335_;
}
else
{
lean_object* v___x_1397_; 
lean_dec(v___y_1370_);
v___x_1397_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1336_ = v___y_1362_;
v___y_1337_ = v___y_1363_;
v___y_1338_ = v___y_1364_;
v___y_1339_ = v___y_1365_;
v___y_1340_ = v___x_1385_;
v___y_1341_ = v___y_1366_;
v___y_1342_ = v___y_1368_;
v___y_1343_ = v___y_1369_;
v___y_1344_ = v___y_1367_;
v___y_1345_ = v___x_1394_;
v___y_1346_ = v___y_1372_;
v___y_1347_ = v___y_1373_;
v___y_1348_ = v___y_1375_;
v___y_1349_ = v___y_1374_;
v___y_1350_ = v___y_1376_;
v___y_1351_ = v___y_1377_;
v___y_1352_ = v___y_1378_;
v___y_1353_ = v___y_1379_;
v___y_1354_ = v___y_1382_;
v___y_1355_ = v___y_1381_;
v___y_1356_ = v___y_1380_;
v___y_1357_ = v___x_1397_;
goto v___jp_1335_;
}
}
v___jp_1398_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
lean_inc_ref(v___y_1414_);
v___x_1421_ = l_Array_append___redArg(v___y_1414_, v___y_1420_);
lean_dec_ref(v___y_1420_);
lean_inc(v___y_1404_);
lean_inc(v___y_1413_);
v___x_1422_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1422_, 0, v___y_1413_);
lean_ctor_set(v___x_1422_, 1, v___y_1404_);
lean_ctor_set(v___x_1422_, 2, v___x_1421_);
if (lean_obj_tag(v___y_1409_) == 1)
{
lean_object* v_val_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v_val_1423_ = lean_ctor_get(v___y_1409_, 0);
lean_inc(v_val_1423_);
lean_dec_ref_known(v___y_1409_, 1);
v___x_1424_ = l_Lean_SourceInfo_fromRef(v_val_1423_, v___x_1154_);
lean_dec(v_val_1423_);
v___x_1425_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_1426_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1424_);
lean_ctor_set(v___x_1426_, 1, v___x_1425_);
v___x_1427_ = l_Array_mkArray1___redArg(v___x_1426_);
v___y_1362_ = v___y_1399_;
v___y_1363_ = v___y_1400_;
v___y_1364_ = v___y_1401_;
v___y_1365_ = v___y_1402_;
v___y_1366_ = v___y_1403_;
v___y_1367_ = v___y_1404_;
v___y_1368_ = v___y_1405_;
v___y_1369_ = v___y_1406_;
v___y_1370_ = v___y_1407_;
v___y_1371_ = v___y_1408_;
v___y_1372_ = v___x_1422_;
v___y_1373_ = v___y_1410_;
v___y_1374_ = v___y_1412_;
v___y_1375_ = v___y_1411_;
v___y_1376_ = v___y_1413_;
v___y_1377_ = v___y_1414_;
v___y_1378_ = v___y_1415_;
v___y_1379_ = v___y_1416_;
v___y_1380_ = v___y_1419_;
v___y_1381_ = v___y_1418_;
v___y_1382_ = v___y_1417_;
v___y_1383_ = v___x_1427_;
goto v___jp_1361_;
}
else
{
lean_object* v___x_1428_; 
lean_dec(v___y_1409_);
v___x_1428_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1362_ = v___y_1399_;
v___y_1363_ = v___y_1400_;
v___y_1364_ = v___y_1401_;
v___y_1365_ = v___y_1402_;
v___y_1366_ = v___y_1403_;
v___y_1367_ = v___y_1404_;
v___y_1368_ = v___y_1405_;
v___y_1369_ = v___y_1406_;
v___y_1370_ = v___y_1407_;
v___y_1371_ = v___y_1408_;
v___y_1372_ = v___x_1422_;
v___y_1373_ = v___y_1410_;
v___y_1374_ = v___y_1412_;
v___y_1375_ = v___y_1411_;
v___y_1376_ = v___y_1413_;
v___y_1377_ = v___y_1414_;
v___y_1378_ = v___y_1415_;
v___y_1379_ = v___y_1416_;
v___y_1380_ = v___y_1419_;
v___y_1381_ = v___y_1418_;
v___y_1382_ = v___y_1417_;
v___y_1383_ = v___x_1428_;
goto v___jp_1361_;
}
}
v___jp_1429_:
{
lean_object* v___y_1447_; uint8_t v___y_1448_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg(v___y_1437_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (!lean_is_scalar(v___y_1433_))
{
lean_object* v_ref_1461_; uint8_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; 
v_ref_1461_ = lean_ctor_get(v___y_1445_, 2);
v___x_1462_ = 0;
v___x_1463_ = l_Lean_SourceInfo_fromRef(v_ref_1461_, v___x_1462_);
v___x_1464_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__10));
v___x_1465_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1464_);
v___x_1466_ = l_Lean_SourceInfo_fromRef(v_tk_1171_, v___x_1154_);
v___x_1467_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__11));
v___x_1468_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1466_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
v___x_1469_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_1470_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_1431_) == 1)
{
lean_object* v_val_1471_; lean_object* v___x_1472_; 
v_val_1471_ = lean_ctor_get(v___y_1431_, 0);
lean_inc(v_val_1471_);
lean_dec_ref_known(v___y_1431_, 1);
v___x_1472_ = l_Array_mkArray1___redArg(v_val_1471_);
v___y_1305_ = v___y_1430_;
v___y_1306_ = v___y_1444_;
v___y_1307_ = v___x_1468_;
v___y_1308_ = v___y_1441_;
v___y_1309_ = v___y_1442_;
v___y_1310_ = v___x_1469_;
v___y_1311_ = v___x_1470_;
v___y_1312_ = v___y_1432_;
v___y_1313_ = v___y_1433_;
v___y_1314_ = v___y_1435_;
v___y_1315_ = v___y_1434_;
v___y_1316_ = v___y_1436_;
v___y_1317_ = v___x_1463_;
v___y_1318_ = v___y_1440_;
v___y_1319_ = v___y_1439_;
v___y_1320_ = v___y_1446_;
v___y_1321_ = v___y_1445_;
v___y_1322_ = v_stxForExecution_1438_;
v___y_1323_ = v___y_1443_;
v___y_1324_ = v___y_1447_;
v___y_1325_ = v___x_1465_;
v___y_1326_ = v___x_1472_;
goto v___jp_1304_;
}
else
{
lean_object* v___x_1473_; 
lean_dec(v___y_1431_);
v___x_1473_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1305_ = v___y_1430_;
v___y_1306_ = v___y_1444_;
v___y_1307_ = v___x_1468_;
v___y_1308_ = v___y_1441_;
v___y_1309_ = v___y_1442_;
v___y_1310_ = v___x_1469_;
v___y_1311_ = v___x_1470_;
v___y_1312_ = v___y_1432_;
v___y_1313_ = v___y_1433_;
v___y_1314_ = v___y_1435_;
v___y_1315_ = v___y_1434_;
v___y_1316_ = v___y_1436_;
v___y_1317_ = v___x_1463_;
v___y_1318_ = v___y_1440_;
v___y_1319_ = v___y_1439_;
v___y_1320_ = v___y_1446_;
v___y_1321_ = v___y_1445_;
v___y_1322_ = v_stxForExecution_1438_;
v___y_1323_ = v___y_1443_;
v___y_1324_ = v___y_1447_;
v___y_1325_ = v___x_1465_;
v___y_1326_ = v___x_1473_;
goto v___jp_1304_;
}
}
else
{
lean_object* v_ref_1449_; uint8_t v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
v_ref_1449_ = lean_ctor_get(v___y_1445_, 2);
v___x_1450_ = 0;
v___x_1451_ = l_Lean_SourceInfo_fromRef(v_ref_1449_, v___x_1450_);
v___x_1452_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__9));
v___x_1453_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1452_);
v___x_1454_ = l_Lean_SourceInfo_fromRef(v_tk_1171_, v___x_1154_);
v___x_1455_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1454_);
lean_ctor_set(v___x_1455_, 1, v___x_1452_);
v___x_1456_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_1457_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_1431_) == 1)
{
lean_object* v_val_1458_; lean_object* v___x_1459_; 
v_val_1458_ = lean_ctor_get(v___y_1431_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___y_1431_, 1);
v___x_1459_ = l_Array_mkArray1___redArg(v_val_1458_);
v___y_1399_ = v___y_1430_;
v___y_1400_ = v___y_1444_;
v___y_1401_ = v___x_1453_;
v___y_1402_ = v___y_1441_;
v___y_1403_ = v___y_1442_;
v___y_1404_ = v___x_1456_;
v___y_1405_ = v___y_1432_;
v___y_1406_ = v___y_1433_;
v___y_1407_ = v___y_1435_;
v___y_1408_ = v___y_1434_;
v___y_1409_ = v___y_1436_;
v___y_1410_ = v___y_1440_;
v___y_1411_ = v___x_1455_;
v___y_1412_ = v___y_1439_;
v___y_1413_ = v___x_1451_;
v___y_1414_ = v___x_1457_;
v___y_1415_ = v___y_1446_;
v___y_1416_ = v___y_1445_;
v___y_1417_ = v_stxForExecution_1438_;
v___y_1418_ = v___y_1443_;
v___y_1419_ = v___y_1447_;
v___y_1420_ = v___x_1459_;
goto v___jp_1398_;
}
else
{
lean_object* v___x_1460_; 
lean_dec(v___y_1431_);
v___x_1460_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1399_ = v___y_1430_;
v___y_1400_ = v___y_1444_;
v___y_1401_ = v___x_1453_;
v___y_1402_ = v___y_1441_;
v___y_1403_ = v___y_1442_;
v___y_1404_ = v___x_1456_;
v___y_1405_ = v___y_1432_;
v___y_1406_ = v___y_1433_;
v___y_1407_ = v___y_1435_;
v___y_1408_ = v___y_1434_;
v___y_1409_ = v___y_1436_;
v___y_1410_ = v___y_1440_;
v___y_1411_ = v___x_1455_;
v___y_1412_ = v___y_1439_;
v___y_1413_ = v___x_1451_;
v___y_1414_ = v___x_1457_;
v___y_1415_ = v___y_1446_;
v___y_1416_ = v___y_1445_;
v___y_1417_ = v_stxForExecution_1438_;
v___y_1418_ = v___y_1443_;
v___y_1419_ = v___y_1447_;
v___y_1420_ = v___x_1460_;
goto v___jp_1398_;
}
}
}
v___jp_1474_:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_inc_ref(v___y_1491_);
v___x_1500_ = l_Array_append___redArg(v___y_1491_, v___y_1499_);
lean_dec_ref(v___y_1499_);
lean_inc(v___y_1482_);
lean_inc(v___y_1477_);
v___x_1501_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1501_, 0, v___y_1477_);
lean_ctor_set(v___x_1501_, 1, v___y_1482_);
lean_ctor_set(v___x_1501_, 2, v___x_1500_);
lean_inc(v___y_1495_);
v___x_1502_ = l_Lean_Syntax_node6(v___y_1477_, v___y_1483_, v___y_1496_, v___y_1495_, v___y_1490_, v___y_1486_, v___y_1487_, v___x_1501_);
v___y_1430_ = v___y_1475_;
v___y_1431_ = v___y_1476_;
v___y_1432_ = v___y_1479_;
v___y_1433_ = v___y_1478_;
v___y_1434_ = v___y_1481_;
v___y_1435_ = v___y_1480_;
v___y_1436_ = v___y_1484_;
v___y_1437_ = v___y_1495_;
v_stxForExecution_1438_ = v___x_1502_;
v___y_1439_ = v___y_1498_;
v___y_1440_ = v___y_1497_;
v___y_1441_ = v___y_1488_;
v___y_1442_ = v___y_1492_;
v___y_1443_ = v___y_1493_;
v___y_1444_ = v___y_1485_;
v___y_1445_ = v___y_1494_;
v___y_1446_ = v___y_1489_;
goto v___jp_1429_;
}
v___jp_1503_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_inc_ref_n(v___y_1519_, 2);
v___x_1527_ = l_Array_append___redArg(v___y_1519_, v___y_1526_);
lean_dec_ref(v___y_1526_);
lean_inc_n(v___y_1509_, 3);
lean_inc_n(v___y_1506_, 5);
v___x_1528_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1528_, 0, v___y_1506_);
lean_ctor_set(v___x_1528_, 1, v___y_1509_);
lean_ctor_set(v___x_1528_, 2, v___x_1527_);
v___x_1529_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_1530_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___y_1506_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v___x_1531_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_1532_ = l_Lean_Syntax_SepArray_ofElems(v___x_1531_, v___y_1510_);
v___x_1533_ = l_Array_append___redArg(v___y_1519_, v___x_1532_);
lean_dec_ref(v___x_1532_);
v___x_1534_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1534_, 0, v___y_1506_);
lean_ctor_set(v___x_1534_, 1, v___y_1509_);
lean_ctor_set(v___x_1534_, 2, v___x_1533_);
v___x_1535_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_1536_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1536_, 0, v___y_1506_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
v___x_1537_ = l_Lean_Syntax_node3(v___y_1506_, v___y_1509_, v___x_1530_, v___x_1534_, v___x_1536_);
if (lean_obj_tag(v___y_1511_) == 1)
{
lean_object* v_val_1538_; lean_object* v___x_1539_; 
v_val_1538_ = lean_ctor_get(v___y_1511_, 0);
lean_inc(v_val_1538_);
v___x_1539_ = l_Array_mkArray1___redArg(v_val_1538_);
v___y_1475_ = v___y_1504_;
v___y_1476_ = v___y_1505_;
v___y_1477_ = v___y_1506_;
v___y_1478_ = v___y_1507_;
v___y_1479_ = v___y_1508_;
v___y_1480_ = v___y_1511_;
v___y_1481_ = v___y_1510_;
v___y_1482_ = v___y_1509_;
v___y_1483_ = v___y_1512_;
v___y_1484_ = v___y_1513_;
v___y_1485_ = v___y_1514_;
v___y_1486_ = v___x_1528_;
v___y_1487_ = v___x_1537_;
v___y_1488_ = v___y_1515_;
v___y_1489_ = v___y_1516_;
v___y_1490_ = v___y_1517_;
v___y_1491_ = v___y_1519_;
v___y_1492_ = v___y_1518_;
v___y_1493_ = v___y_1520_;
v___y_1494_ = v___y_1521_;
v___y_1495_ = v___y_1522_;
v___y_1496_ = v___y_1523_;
v___y_1497_ = v___y_1524_;
v___y_1498_ = v___y_1525_;
v___y_1499_ = v___x_1539_;
goto v___jp_1474_;
}
else
{
lean_object* v___x_1540_; 
v___x_1540_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1475_ = v___y_1504_;
v___y_1476_ = v___y_1505_;
v___y_1477_ = v___y_1506_;
v___y_1478_ = v___y_1507_;
v___y_1479_ = v___y_1508_;
v___y_1480_ = v___y_1511_;
v___y_1481_ = v___y_1510_;
v___y_1482_ = v___y_1509_;
v___y_1483_ = v___y_1512_;
v___y_1484_ = v___y_1513_;
v___y_1485_ = v___y_1514_;
v___y_1486_ = v___x_1528_;
v___y_1487_ = v___x_1537_;
v___y_1488_ = v___y_1515_;
v___y_1489_ = v___y_1516_;
v___y_1490_ = v___y_1517_;
v___y_1491_ = v___y_1519_;
v___y_1492_ = v___y_1518_;
v___y_1493_ = v___y_1520_;
v___y_1494_ = v___y_1521_;
v___y_1495_ = v___y_1522_;
v___y_1496_ = v___y_1523_;
v___y_1497_ = v___y_1524_;
v___y_1498_ = v___y_1525_;
v___y_1499_ = v___x_1540_;
goto v___jp_1474_;
}
}
v___jp_1541_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
lean_inc_ref(v___y_1556_);
v___x_1564_ = l_Array_append___redArg(v___y_1556_, v___y_1563_);
lean_dec_ref(v___y_1563_);
lean_inc(v___y_1547_);
lean_inc(v___y_1544_);
v___x_1565_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1565_, 0, v___y_1544_);
lean_ctor_set(v___x_1565_, 1, v___y_1547_);
lean_ctor_set(v___x_1565_, 2, v___x_1564_);
if (lean_obj_tag(v___y_1551_) == 1)
{
lean_object* v_val_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; 
v_val_1566_ = lean_ctor_get(v___y_1551_, 0);
v___x_1567_ = l_Lean_SourceInfo_fromRef(v_val_1566_, v___x_1154_);
v___x_1568_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_1569_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1567_);
lean_ctor_set(v___x_1569_, 1, v___x_1568_);
v___x_1570_ = l_Array_mkArray1___redArg(v___x_1569_);
v___y_1504_ = v___y_1542_;
v___y_1505_ = v___y_1543_;
v___y_1506_ = v___y_1544_;
v___y_1507_ = v___y_1545_;
v___y_1508_ = v___y_1546_;
v___y_1509_ = v___y_1547_;
v___y_1510_ = v___y_1548_;
v___y_1511_ = v___y_1549_;
v___y_1512_ = v___y_1550_;
v___y_1513_ = v___y_1551_;
v___y_1514_ = v___y_1552_;
v___y_1515_ = v___y_1553_;
v___y_1516_ = v___y_1554_;
v___y_1517_ = v___x_1565_;
v___y_1518_ = v___y_1555_;
v___y_1519_ = v___y_1556_;
v___y_1520_ = v___y_1557_;
v___y_1521_ = v___y_1558_;
v___y_1522_ = v___y_1559_;
v___y_1523_ = v___y_1560_;
v___y_1524_ = v___y_1561_;
v___y_1525_ = v___y_1562_;
v___y_1526_ = v___x_1570_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1571_; 
v___x_1571_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1504_ = v___y_1542_;
v___y_1505_ = v___y_1543_;
v___y_1506_ = v___y_1544_;
v___y_1507_ = v___y_1545_;
v___y_1508_ = v___y_1546_;
v___y_1509_ = v___y_1547_;
v___y_1510_ = v___y_1548_;
v___y_1511_ = v___y_1549_;
v___y_1512_ = v___y_1550_;
v___y_1513_ = v___y_1551_;
v___y_1514_ = v___y_1552_;
v___y_1515_ = v___y_1553_;
v___y_1516_ = v___y_1554_;
v___y_1517_ = v___x_1565_;
v___y_1518_ = v___y_1555_;
v___y_1519_ = v___y_1556_;
v___y_1520_ = v___y_1557_;
v___y_1521_ = v___y_1558_;
v___y_1522_ = v___y_1559_;
v___y_1523_ = v___y_1560_;
v___y_1524_ = v___y_1561_;
v___y_1525_ = v___y_1562_;
v___y_1526_ = v___x_1571_;
goto v___jp_1503_;
}
}
v___jp_1572_:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
lean_inc_ref(v___y_1593_);
v___x_1598_ = l_Array_append___redArg(v___y_1593_, v___y_1597_);
lean_dec_ref(v___y_1597_);
lean_inc(v___y_1588_);
lean_inc(v___y_1587_);
v___x_1599_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1599_, 0, v___y_1587_);
lean_ctor_set(v___x_1599_, 1, v___y_1588_);
lean_ctor_set(v___x_1599_, 2, v___x_1598_);
lean_inc(v___y_1592_);
v___x_1600_ = l_Lean_Syntax_node6(v___y_1587_, v___y_1581_, v___y_1583_, v___y_1592_, v___y_1574_, v___y_1595_, v___y_1585_, v___x_1599_);
v___y_1430_ = v___y_1573_;
v___y_1431_ = v___y_1575_;
v___y_1432_ = v___y_1577_;
v___y_1433_ = v___y_1576_;
v___y_1434_ = v___y_1579_;
v___y_1435_ = v___y_1578_;
v___y_1436_ = v___y_1580_;
v___y_1437_ = v___y_1592_;
v_stxForExecution_1438_ = v___x_1600_;
v___y_1439_ = v___y_1596_;
v___y_1440_ = v___y_1594_;
v___y_1441_ = v___y_1584_;
v___y_1442_ = v___y_1589_;
v___y_1443_ = v___y_1590_;
v___y_1444_ = v___y_1582_;
v___y_1445_ = v___y_1591_;
v___y_1446_ = v___y_1586_;
goto v___jp_1429_;
}
v___jp_1601_:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
lean_inc_ref_n(v___y_1621_, 2);
v___x_1625_ = l_Array_append___redArg(v___y_1621_, v___y_1624_);
lean_dec_ref(v___y_1624_);
lean_inc_n(v___y_1616_, 3);
lean_inc_n(v___y_1615_, 5);
v___x_1626_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1626_, 0, v___y_1615_);
lean_ctor_set(v___x_1626_, 1, v___y_1616_);
lean_ctor_set(v___x_1626_, 2, v___x_1625_);
v___x_1627_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_1628_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1628_, 0, v___y_1615_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
v___x_1629_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_1630_ = l_Lean_Syntax_SepArray_ofElems(v___x_1629_, v___y_1607_);
v___x_1631_ = l_Array_append___redArg(v___y_1621_, v___x_1630_);
lean_dec_ref(v___x_1630_);
v___x_1632_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1632_, 0, v___y_1615_);
lean_ctor_set(v___x_1632_, 1, v___y_1616_);
lean_ctor_set(v___x_1632_, 2, v___x_1631_);
v___x_1633_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_1634_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1634_, 0, v___y_1615_);
lean_ctor_set(v___x_1634_, 1, v___x_1633_);
v___x_1635_ = l_Lean_Syntax_node3(v___y_1615_, v___y_1616_, v___x_1628_, v___x_1632_, v___x_1634_);
if (lean_obj_tag(v___y_1608_) == 1)
{
lean_object* v_val_1636_; lean_object* v___x_1637_; 
v_val_1636_ = lean_ctor_get(v___y_1608_, 0);
lean_inc(v_val_1636_);
v___x_1637_ = l_Array_mkArray1___redArg(v_val_1636_);
v___y_1573_ = v___y_1602_;
v___y_1574_ = v___y_1603_;
v___y_1575_ = v___y_1604_;
v___y_1576_ = v___y_1605_;
v___y_1577_ = v___y_1606_;
v___y_1578_ = v___y_1608_;
v___y_1579_ = v___y_1607_;
v___y_1580_ = v___y_1609_;
v___y_1581_ = v___y_1610_;
v___y_1582_ = v___y_1611_;
v___y_1583_ = v___y_1613_;
v___y_1584_ = v___y_1612_;
v___y_1585_ = v___x_1635_;
v___y_1586_ = v___y_1614_;
v___y_1587_ = v___y_1615_;
v___y_1588_ = v___y_1616_;
v___y_1589_ = v___y_1617_;
v___y_1590_ = v___y_1618_;
v___y_1591_ = v___y_1619_;
v___y_1592_ = v___y_1620_;
v___y_1593_ = v___y_1621_;
v___y_1594_ = v___y_1622_;
v___y_1595_ = v___x_1626_;
v___y_1596_ = v___y_1623_;
v___y_1597_ = v___x_1637_;
goto v___jp_1572_;
}
else
{
lean_object* v___x_1638_; 
v___x_1638_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1573_ = v___y_1602_;
v___y_1574_ = v___y_1603_;
v___y_1575_ = v___y_1604_;
v___y_1576_ = v___y_1605_;
v___y_1577_ = v___y_1606_;
v___y_1578_ = v___y_1608_;
v___y_1579_ = v___y_1607_;
v___y_1580_ = v___y_1609_;
v___y_1581_ = v___y_1610_;
v___y_1582_ = v___y_1611_;
v___y_1583_ = v___y_1613_;
v___y_1584_ = v___y_1612_;
v___y_1585_ = v___x_1635_;
v___y_1586_ = v___y_1614_;
v___y_1587_ = v___y_1615_;
v___y_1588_ = v___y_1616_;
v___y_1589_ = v___y_1617_;
v___y_1590_ = v___y_1618_;
v___y_1591_ = v___y_1619_;
v___y_1592_ = v___y_1620_;
v___y_1593_ = v___y_1621_;
v___y_1594_ = v___y_1622_;
v___y_1595_ = v___x_1626_;
v___y_1596_ = v___y_1623_;
v___y_1597_ = v___x_1638_;
goto v___jp_1572_;
}
}
v___jp_1639_:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; 
lean_inc_ref(v___y_1658_);
v___x_1662_ = l_Array_append___redArg(v___y_1658_, v___y_1661_);
lean_dec_ref(v___y_1661_);
lean_inc(v___y_1653_);
lean_inc(v___y_1652_);
v___x_1663_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1663_, 0, v___y_1652_);
lean_ctor_set(v___x_1663_, 1, v___y_1653_);
lean_ctor_set(v___x_1663_, 2, v___x_1662_);
if (lean_obj_tag(v___y_1646_) == 1)
{
lean_object* v_val_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v_val_1664_ = lean_ctor_get(v___y_1646_, 0);
v___x_1665_ = l_Lean_SourceInfo_fromRef(v_val_1664_, v___x_1154_);
v___x_1666_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_1667_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = l_Array_mkArray1___redArg(v___x_1667_);
v___y_1602_ = v___y_1640_;
v___y_1603_ = v___x_1663_;
v___y_1604_ = v___y_1641_;
v___y_1605_ = v___y_1642_;
v___y_1606_ = v___y_1643_;
v___y_1607_ = v___y_1644_;
v___y_1608_ = v___y_1645_;
v___y_1609_ = v___y_1646_;
v___y_1610_ = v___y_1647_;
v___y_1611_ = v___y_1648_;
v___y_1612_ = v___y_1649_;
v___y_1613_ = v___y_1650_;
v___y_1614_ = v___y_1651_;
v___y_1615_ = v___y_1652_;
v___y_1616_ = v___y_1653_;
v___y_1617_ = v___y_1654_;
v___y_1618_ = v___y_1655_;
v___y_1619_ = v___y_1656_;
v___y_1620_ = v___y_1657_;
v___y_1621_ = v___y_1658_;
v___y_1622_ = v___y_1659_;
v___y_1623_ = v___y_1660_;
v___y_1624_ = v___x_1668_;
goto v___jp_1601_;
}
else
{
lean_object* v___x_1669_; 
v___x_1669_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1602_ = v___y_1640_;
v___y_1603_ = v___x_1663_;
v___y_1604_ = v___y_1641_;
v___y_1605_ = v___y_1642_;
v___y_1606_ = v___y_1643_;
v___y_1607_ = v___y_1644_;
v___y_1608_ = v___y_1645_;
v___y_1609_ = v___y_1646_;
v___y_1610_ = v___y_1647_;
v___y_1611_ = v___y_1648_;
v___y_1612_ = v___y_1649_;
v___y_1613_ = v___y_1650_;
v___y_1614_ = v___y_1651_;
v___y_1615_ = v___y_1652_;
v___y_1616_ = v___y_1653_;
v___y_1617_ = v___y_1654_;
v___y_1618_ = v___y_1655_;
v___y_1619_ = v___y_1656_;
v___y_1620_ = v___y_1657_;
v___y_1621_ = v___y_1658_;
v___y_1622_ = v___y_1659_;
v___y_1623_ = v___y_1660_;
v___y_1624_ = v___x_1669_;
goto v___jp_1601_;
}
}
v___jp_1670_:
{
if (!lean_is_scalar(v___y_1673_))
{
lean_object* v_ref_1699_; uint8_t v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v_ref_1699_ = lean_ctor_get(v___y_1685_, 2);
v___x_1700_ = 0;
v___x_1701_ = l_Lean_SourceInfo_fromRef(v_ref_1699_, v___x_1700_);
v___x_1702_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__10));
lean_inc_ref(v___x_1157_);
lean_inc_ref(v___x_1156_);
lean_inc_ref(v___x_1155_);
v___x_1703_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1702_);
v___x_1704_ = l_Lean_SourceInfo_fromRef(v_tk_1171_, v___x_1154_);
v___x_1705_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__11));
v___x_1706_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1704_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_1708_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_1672_) == 1)
{
lean_object* v_val_1709_; lean_object* v___x_1710_; 
v_val_1709_ = lean_ctor_get(v___y_1672_, 0);
lean_inc(v_val_1709_);
v___x_1710_ = l_Array_mkArray1___redArg(v_val_1709_);
v___y_1542_ = v___y_1671_;
v___y_1543_ = v___y_1672_;
v___y_1544_ = v___x_1701_;
v___y_1545_ = v___y_1673_;
v___y_1546_ = v___y_1674_;
v___y_1547_ = v___x_1707_;
v___y_1548_ = v_argsArray_1678_;
v___y_1549_ = v___y_1675_;
v___y_1550_ = v___x_1703_;
v___y_1551_ = v___y_1677_;
v___y_1552_ = v___y_1684_;
v___y_1553_ = v___y_1681_;
v___y_1554_ = v___y_1686_;
v___y_1555_ = v___y_1682_;
v___y_1556_ = v___x_1708_;
v___y_1557_ = v___y_1683_;
v___y_1558_ = v___y_1685_;
v___y_1559_ = v___y_1676_;
v___y_1560_ = v___x_1706_;
v___y_1561_ = v___y_1680_;
v___y_1562_ = v___y_1679_;
v___y_1563_ = v___x_1710_;
goto v___jp_1541_;
}
else
{
lean_object* v___x_1711_; 
v___x_1711_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1542_ = v___y_1671_;
v___y_1543_ = v___y_1672_;
v___y_1544_ = v___x_1701_;
v___y_1545_ = v___y_1673_;
v___y_1546_ = v___y_1674_;
v___y_1547_ = v___x_1707_;
v___y_1548_ = v_argsArray_1678_;
v___y_1549_ = v___y_1675_;
v___y_1550_ = v___x_1703_;
v___y_1551_ = v___y_1677_;
v___y_1552_ = v___y_1684_;
v___y_1553_ = v___y_1681_;
v___y_1554_ = v___y_1686_;
v___y_1555_ = v___y_1682_;
v___y_1556_ = v___x_1708_;
v___y_1557_ = v___y_1683_;
v___y_1558_ = v___y_1685_;
v___y_1559_ = v___y_1676_;
v___y_1560_ = v___x_1706_;
v___y_1561_ = v___y_1680_;
v___y_1562_ = v___y_1679_;
v___y_1563_ = v___x_1711_;
goto v___jp_1541_;
}
}
else
{
lean_object* v_ref_1687_; uint8_t v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v_ref_1687_ = lean_ctor_get(v___y_1685_, 2);
v___x_1688_ = 0;
v___x_1689_ = l_Lean_SourceInfo_fromRef(v_ref_1687_, v___x_1688_);
v___x_1690_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__9));
lean_inc_ref(v___x_1157_);
lean_inc_ref(v___x_1156_);
lean_inc_ref(v___x_1155_);
v___x_1691_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1690_);
v___x_1692_ = l_Lean_SourceInfo_fromRef(v_tk_1171_, v___x_1154_);
v___x_1693_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
lean_ctor_set(v___x_1693_, 1, v___x_1690_);
v___x_1694_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_1695_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_1672_) == 1)
{
lean_object* v_val_1696_; lean_object* v___x_1697_; 
v_val_1696_ = lean_ctor_get(v___y_1672_, 0);
lean_inc(v_val_1696_);
v___x_1697_ = l_Array_mkArray1___redArg(v_val_1696_);
v___y_1640_ = v___y_1671_;
v___y_1641_ = v___y_1672_;
v___y_1642_ = v___y_1673_;
v___y_1643_ = v___y_1674_;
v___y_1644_ = v_argsArray_1678_;
v___y_1645_ = v___y_1675_;
v___y_1646_ = v___y_1677_;
v___y_1647_ = v___x_1691_;
v___y_1648_ = v___y_1684_;
v___y_1649_ = v___y_1681_;
v___y_1650_ = v___x_1693_;
v___y_1651_ = v___y_1686_;
v___y_1652_ = v___x_1689_;
v___y_1653_ = v___x_1694_;
v___y_1654_ = v___y_1682_;
v___y_1655_ = v___y_1683_;
v___y_1656_ = v___y_1685_;
v___y_1657_ = v___y_1676_;
v___y_1658_ = v___x_1695_;
v___y_1659_ = v___y_1680_;
v___y_1660_ = v___y_1679_;
v___y_1661_ = v___x_1697_;
goto v___jp_1639_;
}
else
{
lean_object* v___x_1698_; 
v___x_1698_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_1640_ = v___y_1671_;
v___y_1641_ = v___y_1672_;
v___y_1642_ = v___y_1673_;
v___y_1643_ = v___y_1674_;
v___y_1644_ = v_argsArray_1678_;
v___y_1645_ = v___y_1675_;
v___y_1646_ = v___y_1677_;
v___y_1647_ = v___x_1691_;
v___y_1648_ = v___y_1684_;
v___y_1649_ = v___y_1681_;
v___y_1650_ = v___x_1693_;
v___y_1651_ = v___y_1686_;
v___y_1652_ = v___x_1689_;
v___y_1653_ = v___x_1694_;
v___y_1654_ = v___y_1682_;
v___y_1655_ = v___y_1683_;
v___y_1656_ = v___y_1685_;
v___y_1657_ = v___y_1676_;
v___y_1658_ = v___x_1695_;
v___y_1659_ = v___y_1680_;
v___y_1660_ = v___y_1679_;
v___y_1661_ = v___x_1698_;
goto v___jp_1639_;
}
}
}
v___jp_1712_:
{
lean_object* v___y_1730_; uint8_t v___y_1731_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1725_, v___y_1717_, v___y_1726_, v___y_1728_, v___y_1722_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v___y_1732_; uint8_t v___y_1733_; 
{
struct lean_results_1 _res = l_Lean_LibrarySuggestions_select(v___y_1730_, v___y_1729_, v___y_1717_, v___y_1726_, v___y_1728_, v___y_1722_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
if (v___y_1733_ == 0)
{
size_t v_sz_1734_; size_t v___x_1735_; lean_object* v___y_1736_; uint8_t v___y_1737_; 
v_sz_1734_ = lean_array_size(v___y_1732_);
v___x_1735_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__3(v___y_1732_, v_sz_1734_, v___x_1735_, v___y_1716_, v___y_1723_, v___y_1725_, v___y_1724_, v___y_1714_, v___y_1717_, v___y_1726_, v___y_1728_, v___y_1722_);
v___y_1736_ = _res.v0;
v___y_1737_ = _res.v1;
}
lean_dec(v___y_1732_);
if (v___y_1737_ == 0)
{
v___y_1671_ = v___y_1713_;
v___y_1672_ = v___y_1715_;
v___y_1673_ = v___y_1718_;
v___y_1674_ = v___y_1719_;
v___y_1675_ = v___y_1720_;
v___y_1676_ = v___y_1727_;
v___y_1677_ = v___y_1721_;
v_argsArray_1678_ = v___y_1736_;
v___y_1679_ = v___y_1723_;
v___y_1680_ = v___y_1725_;
v___y_1681_ = v___y_1724_;
v___y_1682_ = v___y_1714_;
v___y_1683_ = v___y_1717_;
v___y_1684_ = v___y_1726_;
v___y_1685_ = v___y_1728_;
v___y_1686_ = v___y_1722_;
goto v___jp_1670_;
}
else
{
uint8_t v_tag_1738_; 
lean_dec(v___y_1727_);
lean_dec(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec(v___y_1718_);
lean_dec(v___y_1715_);
lean_dec(v___y_1713_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
v_tag_1738_ = 1;
struct lean_results_1 _res = {v___y_1736_, v_tag_1738_};
return _res;
}
}
else
{
uint8_t v_tag_1739_; 
lean_dec(v___y_1727_);
lean_dec(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec(v___y_1713_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
v_tag_1739_ = 1;
struct lean_results_1 _res = {v___y_1732_, v_tag_1739_};
return _res;
}
}
else
{
uint8_t v_tag_1740_; 
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1727_);
lean_dec(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec(v___y_1713_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
v_tag_1740_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1740_};
return _res;
}
}
v___jp_1741_:
{
lean_object* v_config_1759_; uint8_t v_suggestions_1760_; 
v_config_1759_ = lean_ctor_get(v___y_1753_, 0);
lean_inc_ref(v_config_1759_);
lean_dec_ref(v___y_1753_);
v_suggestions_1760_ = lean_ctor_get_uint8(v_config_1759_, sizeof(void*)*3 + 26);
if (v_suggestions_1760_ == 0)
{
lean_dec_ref(v_config_1759_);
lean_dec_ref(v___f_1158_);
v___y_1671_ = v___y_1742_;
v___y_1672_ = v___y_1744_;
v___y_1673_ = v___y_1746_;
v___y_1674_ = v___y_1747_;
v___y_1675_ = v___y_1748_;
v___y_1676_ = v___y_1756_;
v___y_1677_ = v___y_1749_;
v_argsArray_1678_ = v___y_1758_;
v___y_1679_ = v___y_1751_;
v___y_1680_ = v___y_1754_;
v___y_1681_ = v___y_1752_;
v___y_1682_ = v___y_1743_;
v___y_1683_ = v___y_1745_;
v___y_1684_ = v___y_1755_;
v___y_1685_ = v___y_1757_;
v___y_1686_ = v___y_1750_;
goto v___jp_1670_;
}
else
{
lean_object* v_maxSuggestions_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v_maxSuggestions_1761_ = lean_ctor_get(v_config_1759_, 2);
lean_inc(v_maxSuggestions_1761_);
lean_dec_ref(v_config_1759_);
v___x_1762_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__12));
v___x_1763_ = lean_box(0);
if (!lean_is_scalar(v_maxSuggestions_1761_))
{
lean_object* v_val_1766_; lean_object* v___x_1767_; 
v_val_1766_ = lean_ctor_get(v_maxSuggestions_1761_, 0);
lean_inc(v_val_1766_);
lean_dec_ref_known(v_maxSuggestions_1761_, 1);
v___x_1767_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1767_, 0, v_val_1766_);
lean_ctor_set(v___x_1767_, 1, v___x_1762_);
lean_ctor_set(v___x_1767_, 2, v___f_1158_);
lean_ctor_set(v___x_1767_, 3, v___x_1763_);
v___y_1713_ = v___y_1742_;
v___y_1714_ = v___y_1743_;
v___y_1715_ = v___y_1744_;
v___y_1716_ = v___y_1758_;
v___y_1717_ = v___y_1745_;
v___y_1718_ = v___y_1746_;
v___y_1719_ = v___y_1747_;
v___y_1720_ = v___y_1748_;
v___y_1721_ = v___y_1749_;
v___y_1722_ = v___y_1750_;
v___y_1723_ = v___y_1751_;
v___y_1724_ = v___y_1752_;
v___y_1725_ = v___y_1754_;
v___y_1726_ = v___y_1755_;
v___y_1727_ = v___y_1756_;
v___y_1728_ = v___y_1757_;
v___y_1729_ = v___x_1767_;
goto v___jp_1712_;
}
else
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1764_ = lean_unsigned_to_nat(100u);
v___x_1765_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
lean_ctor_set(v___x_1765_, 1, v___x_1762_);
lean_ctor_set(v___x_1765_, 2, v___f_1158_);
lean_ctor_set(v___x_1765_, 3, v___x_1763_);
v___y_1713_ = v___y_1742_;
v___y_1714_ = v___y_1743_;
v___y_1715_ = v___y_1744_;
v___y_1716_ = v___y_1758_;
v___y_1717_ = v___y_1745_;
v___y_1718_ = v___y_1746_;
v___y_1719_ = v___y_1747_;
v___y_1720_ = v___y_1748_;
v___y_1721_ = v___y_1749_;
v___y_1722_ = v___y_1750_;
v___y_1723_ = v___y_1751_;
v___y_1724_ = v___y_1752_;
v___y_1725_ = v___y_1754_;
v___y_1726_ = v___y_1755_;
v___y_1727_ = v___y_1756_;
v___y_1728_ = v___y_1757_;
v___y_1729_ = v___x_1765_;
goto v___jp_1712_;
}
}
}
v___jp_1768_:
{
uint8_t v___x_1783_; lean_object* v___y_1784_; uint8_t v___y_1785_; 
v___x_1783_ = 0;
lean_inc(v___y_1774_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabSimpConfig___redArg(v___y_1774_, v___x_1783_, v___y_1778_, v___y_1772_, v___y_1775_);
v___y_1784_ = _res.v0;
v___y_1785_ = _res.v1;
}
if (v___y_1785_ == 0)
{
if (lean_obj_tag(v___y_1779_) == 1)
{
lean_object* v_val_1786_; lean_object* v___x_1787_; 
v_val_1786_ = lean_ctor_get(v___y_1779_, 0);
lean_inc(v_val_1786_);
lean_dec_ref_known(v___y_1779_, 1);
v___x_1787_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_val_1786_);
lean_dec(v_val_1786_);
lean_inc(v___y_1769_);
v___y_1742_ = v___y_1769_;
v___y_1743_ = v___y_1781_;
v___y_1744_ = v___y_1782_;
v___y_1745_ = v___y_1773_;
v___y_1746_ = v___y_1780_;
v___y_1747_ = v___x_1783_;
v___y_1748_ = v___y_1769_;
v___y_1749_ = v___y_1770_;
v___y_1750_ = v___y_1775_;
v___y_1751_ = v___y_1778_;
v___y_1752_ = v___y_1771_;
v___y_1753_ = v___y_1784_;
v___y_1754_ = v___y_1776_;
v___y_1755_ = v___y_1777_;
v___y_1756_ = v___y_1774_;
v___y_1757_ = v___y_1772_;
v___y_1758_ = v___x_1787_;
goto v___jp_1741_;
}
else
{
lean_object* v___x_1788_; 
lean_dec(v___y_1779_);
v___x_1788_ = ((lean_object*)(l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0));
lean_inc(v___y_1769_);
v___y_1742_ = v___y_1769_;
v___y_1743_ = v___y_1781_;
v___y_1744_ = v___y_1782_;
v___y_1745_ = v___y_1773_;
v___y_1746_ = v___y_1780_;
v___y_1747_ = v___x_1783_;
v___y_1748_ = v___y_1769_;
v___y_1749_ = v___y_1770_;
v___y_1750_ = v___y_1775_;
v___y_1751_ = v___y_1778_;
v___y_1752_ = v___y_1771_;
v___y_1753_ = v___y_1784_;
v___y_1754_ = v___y_1776_;
v___y_1755_ = v___y_1777_;
v___y_1756_ = v___y_1774_;
v___y_1757_ = v___y_1772_;
v___y_1758_ = v___x_1788_;
goto v___jp_1741_;
}
}
else
{
uint8_t v_tag_1789_; 
lean_dec(v___y_1782_);
lean_dec(v___y_1780_);
lean_dec(v___y_1779_);
lean_dec(v___y_1774_);
lean_dec(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
v_tag_1789_ = 1;
struct lean_results_1 _res = {v___y_1784_, v_tag_1789_};
return _res;
}
}
v___jp_1790_:
{
lean_object* v___x_1805_; 
v___x_1805_ = l_Lean_Syntax_getOptional_x3f(v___y_1802_);
lean_dec(v___y_1802_);
if (!lean_is_scalar(v___x_1805_))
{
lean_object* v_val_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1814_; 
v_val_1807_ = lean_ctor_get(v___x_1805_, 0);
v_isSharedCheck_1814_ = !lean_is_exclusive(v___x_1805_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1809_ = v___x_1805_;
v_isShared_1810_ = v_isSharedCheck_1814_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_val_1807_);
lean_dec(v___x_1805_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1814_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1812_; 
if (v_isShared_1810_ == 0)
{
v___x_1812_ = v___x_1809_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v_val_1807_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
v___y_1769_ = v___y_1804_;
v___y_1770_ = v___y_1794_;
v___y_1771_ = v___y_1797_;
v___y_1772_ = v___y_1803_;
v___y_1773_ = v___y_1793_;
v___y_1774_ = v___y_1801_;
v___y_1775_ = v___y_1796_;
v___y_1776_ = v___y_1799_;
v___y_1777_ = v___y_1800_;
v___y_1778_ = v___y_1795_;
v___y_1779_ = v___y_1798_;
v___y_1780_ = v___y_1792_;
v___y_1781_ = v___y_1791_;
v___y_1782_ = v___x_1812_;
goto v___jp_1768_;
}
}
}
else
{
lean_object* v___x_1806_; 
v___x_1806_ = lean_box(0);
v___y_1769_ = v___y_1804_;
v___y_1770_ = v___y_1794_;
v___y_1771_ = v___y_1797_;
v___y_1772_ = v___y_1803_;
v___y_1773_ = v___y_1793_;
v___y_1774_ = v___y_1801_;
v___y_1775_ = v___y_1796_;
v___y_1776_ = v___y_1799_;
v___y_1777_ = v___y_1800_;
v___y_1778_ = v___y_1795_;
v___y_1779_ = v___y_1798_;
v___y_1780_ = v___y_1792_;
v___y_1781_ = v___y_1791_;
v___y_1782_ = v___x_1806_;
goto v___jp_1768_;
}
}
v___jp_1815_:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1830_ = lean_unsigned_to_nat(4u);
v___x_1831_ = l_Lean_Syntax_getArg(v___y_1816_, v___x_1830_);
lean_dec(v___y_1816_);
v___x_1832_ = l_Lean_Syntax_getOptional_x3f(v___x_1831_);
lean_dec(v___x_1831_);
if (!lean_is_scalar(v___x_1832_))
{
lean_object* v_val_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1841_; 
v_val_1834_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1841_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1841_ == 0)
{
v___x_1836_ = v___x_1832_;
v_isShared_1837_ = v_isSharedCheck_1841_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_val_1834_);
lean_dec(v___x_1832_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1841_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1839_; 
if (v_isShared_1837_ == 0)
{
v___x_1839_ = v___x_1836_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v_val_1834_);
v___x_1839_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
v___y_1791_ = v___y_1825_;
v___y_1792_ = v___y_1817_;
v___y_1793_ = v___y_1826_;
v___y_1794_ = v___y_1819_;
v___y_1795_ = v___y_1822_;
v___y_1796_ = v___y_1829_;
v___y_1797_ = v___y_1824_;
v___y_1798_ = v_args_1821_;
v___y_1799_ = v___y_1823_;
v___y_1800_ = v___y_1827_;
v___y_1801_ = v___y_1818_;
v___y_1802_ = v___y_1820_;
v___y_1803_ = v___y_1828_;
v___y_1804_ = v___x_1839_;
goto v___jp_1790_;
}
}
}
else
{
lean_object* v___x_1833_; 
v___x_1833_ = lean_box(0);
v___y_1791_ = v___y_1825_;
v___y_1792_ = v___y_1817_;
v___y_1793_ = v___y_1826_;
v___y_1794_ = v___y_1819_;
v___y_1795_ = v___y_1822_;
v___y_1796_ = v___y_1829_;
v___y_1797_ = v___y_1824_;
v___y_1798_ = v_args_1821_;
v___y_1799_ = v___y_1823_;
v___y_1800_ = v___y_1827_;
v___y_1801_ = v___y_1818_;
v___y_1802_ = v___y_1820_;
v___y_1803_ = v___y_1828_;
v___y_1804_ = v___x_1833_;
goto v___jp_1790_;
}
}
v___jp_1843_:
{
lean_object* v___x_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
v___x_1857_ = lean_unsigned_to_nat(3u);
v___x_1858_ = l_Lean_Syntax_getArg(v___y_1844_, v___x_1857_);
v___x_1859_ = l_Lean_Syntax_isNone(v___x_1858_);
if (v___x_1859_ == 0)
{
uint8_t v___x_1860_; 
lean_inc(v___x_1858_);
v___x_1860_ = l_Lean_Syntax_matchesNull(v___x_1858_, v___x_1842_);
if (v___x_1860_ == 0)
{
lean_dec(v___x_1858_);
lean_dec(v_o_1848_);
lean_dec(v___y_1847_);
lean_dec(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1863_ = l_Lean_Syntax_getArg(v___x_1858_, v___x_1170_);
lean_dec(v___x_1858_);
v___x_1864_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__13));
lean_inc_ref(v___x_1157_);
lean_inc_ref(v___x_1156_);
lean_inc_ref(v___x_1155_);
v___x_1865_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1864_);
lean_inc(v___x_1863_);
v___x_1866_ = l_Lean_Syntax_isOfKind(v___x_1863_, v___x_1865_);
lean_dec(v___x_1865_);
if (v___x_1866_ == 0)
{
lean_dec(v___x_1863_);
lean_dec(v_o_1848_);
lean_dec(v___y_1847_);
lean_dec(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_1869_; lean_object* v_args_1870_; lean_object* v___x_1871_; 
v___x_1869_ = l_Lean_Syntax_getArg(v___x_1863_, v___x_1842_);
lean_dec(v___x_1863_);
v_args_1870_ = l_Lean_Syntax_getArgs(v___x_1869_);
lean_dec(v___x_1869_);
v___x_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1871_, 0, v_args_1870_);
v___y_1816_ = v___y_1844_;
v___y_1817_ = v___y_1845_;
v___y_1818_ = v___y_1846_;
v___y_1819_ = v_o_1848_;
v___y_1820_ = v___y_1847_;
v_args_1821_ = v___x_1871_;
v___y_1822_ = v___y_1849_;
v___y_1823_ = v___y_1850_;
v___y_1824_ = v___y_1851_;
v___y_1825_ = v___y_1852_;
v___y_1826_ = v___y_1853_;
v___y_1827_ = v___y_1854_;
v___y_1828_ = v___y_1855_;
v___y_1829_ = v___y_1856_;
goto v___jp_1815_;
}
}
}
else
{
lean_object* v___x_1872_; 
lean_dec(v___x_1858_);
v___x_1872_ = lean_box(0);
v___y_1816_ = v___y_1844_;
v___y_1817_ = v___y_1845_;
v___y_1818_ = v___y_1846_;
v___y_1819_ = v_o_1848_;
v___y_1820_ = v___y_1847_;
v_args_1821_ = v___x_1872_;
v___y_1822_ = v___y_1849_;
v___y_1823_ = v___y_1850_;
v___y_1824_ = v___y_1851_;
v___y_1825_ = v___y_1852_;
v___y_1826_ = v___y_1853_;
v___y_1827_ = v___y_1854_;
v___y_1828_ = v___y_1855_;
v___y_1829_ = v___y_1856_;
goto v___jp_1815_;
}
}
v___jp_1873_:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1883_ = lean_unsigned_to_nat(2u);
v___x_1884_ = l_Lean_Syntax_getArg(v_stx_1153_, v___x_1883_);
v___x_1885_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__14));
lean_inc_ref(v___x_1157_);
lean_inc_ref(v___x_1156_);
lean_inc_ref(v___x_1155_);
v___x_1886_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1885_);
lean_inc(v___x_1884_);
v___x_1887_ = l_Lean_Syntax_isOfKind(v___x_1884_, v___x_1886_);
lean_dec(v___x_1886_);
if (v___x_1887_ == 0)
{
lean_dec(v___x_1884_);
lean_dec(v_bang_1874_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_cfg_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; uint8_t v___x_1893_; 
v_cfg_1890_ = l_Lean_Syntax_getArg(v___x_1884_, v___x_1170_);
v___x_1891_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__15));
lean_inc_ref(v___x_1157_);
lean_inc_ref(v___x_1156_);
lean_inc_ref(v___x_1155_);
v___x_1892_ = l_Lean_Name_mkStr4(v___x_1155_, v___x_1156_, v___x_1157_, v___x_1891_);
lean_inc(v_cfg_1890_);
v___x_1893_ = l_Lean_Syntax_isOfKind(v_cfg_1890_, v___x_1892_);
lean_dec(v___x_1892_);
if (v___x_1893_ == 0)
{
lean_dec(v_cfg_1890_);
lean_dec(v___x_1884_);
lean_dec(v_bang_1874_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_1896_; lean_object* v___x_1897_; uint8_t v___x_1898_; 
v___x_1896_ = l_Lean_Syntax_getArg(v___x_1884_, v___x_1842_);
v___x_1897_ = l_Lean_Syntax_getArg(v___x_1884_, v___x_1883_);
v___x_1898_ = l_Lean_Syntax_isNone(v___x_1897_);
if (v___x_1898_ == 0)
{
uint8_t v___x_1899_; 
lean_inc(v___x_1897_);
v___x_1899_ = l_Lean_Syntax_matchesNull(v___x_1897_, v___x_1842_);
if (v___x_1899_ == 0)
{
lean_dec(v___x_1897_);
lean_dec(v___x_1896_);
lean_dec(v_cfg_1890_);
lean_dec(v___x_1884_);
lean_dec(v_bang_1874_);
lean_dec(v_tk_1171_);
lean_dec_ref(v___f_1158_);
lean_dec_ref(v___x_1157_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v___x_1155_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_o_1902_; lean_object* v___x_1903_; 
v_o_1902_ = l_Lean_Syntax_getArg(v___x_1897_, v___x_1170_);
lean_dec(v___x_1897_);
v___x_1903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1903_, 0, v_o_1902_);
v___y_1844_ = v___x_1884_;
v___y_1845_ = v_bang_1874_;
v___y_1846_ = v_cfg_1890_;
v___y_1847_ = v___x_1896_;
v_o_1848_ = v___x_1903_;
v___y_1849_ = v___y_1875_;
v___y_1850_ = v___y_1876_;
v___y_1851_ = v___y_1877_;
v___y_1852_ = v___y_1878_;
v___y_1853_ = v___y_1879_;
v___y_1854_ = v___y_1880_;
v___y_1855_ = v___y_1881_;
v___y_1856_ = v___y_1882_;
goto v___jp_1843_;
}
}
else
{
lean_object* v___x_1904_; 
lean_dec(v___x_1897_);
v___x_1904_ = lean_box(0);
v___y_1844_ = v___x_1884_;
v___y_1845_ = v_bang_1874_;
v___y_1846_ = v_cfg_1890_;
v___y_1847_ = v___x_1896_;
v_o_1848_ = v___x_1904_;
v___y_1849_ = v___y_1875_;
v___y_1850_ = v___y_1876_;
v___y_1851_ = v___y_1877_;
v___y_1852_ = v___y_1878_;
v___y_1853_ = v___y_1879_;
v___y_1854_ = v___y_1880_;
v___y_1855_ = v___y_1881_;
v___y_1856_ = v___y_1882_;
goto v___jp_1843_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___lam__2___boxed(lean_object* v___x_1913_, lean_object* v_stx_1914_, lean_object* v___x_1915_, lean_object* v___x_1916_, lean_object* v___x_1917_, lean_object* v___x_1918_, lean_object* v___f_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
uint8_t v___x_29087__boxed_1929_; uint8_t v___x_29088__boxed_1930_; lean_object* v_res_1931_; 
v___x_29087__boxed_1929_ = lean_unbox(v___x_1913_);
v___x_29088__boxed_1930_ = lean_unbox(v___x_1915_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalSimpTrace___lam__2(v___x_29087__boxed_1929_, v_stx_1914_, v___x_29088__boxed_1930_, v___x_1916_, v___x_1917_, v___x_1918_, v___f_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_);
v_res_1931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1931_, 0, _res.v0);
}
lean_dec(v___y_1927_);
lean_dec_ref(v___y_1926_);
lean_dec(v___y_1925_);
lean_dec_ref(v___y_1924_);
lean_dec(v___y_1923_);
lean_dec_ref(v___y_1922_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v_stx_1914_);
return v_res_1931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpTrace(lean_object* v_stx_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_){
_start:
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; uint8_t v___x_1955_; uint8_t v___x_1956_; lean_object* v___f_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___y_1960_; lean_object* v___x_1961_; 
v___x_1951_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0));
v___x_1952_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1));
v___x_1953_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2));
v___x_1954_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___closed__1));
lean_inc(v_stx_1941_);
v___x_1955_ = l_Lean_Syntax_isOfKind(v_stx_1941_, v___x_1954_);
v___x_1956_ = 1;
v___f_1957_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___closed__2));
v___x_1958_ = lean_box(v___x_1955_);
v___x_1959_ = lean_box(v___x_1956_);
v___y_1960_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___boxed), 16, 7);
lean_closure_set(v___y_1960_, 0, v___x_1958_);
lean_closure_set(v___y_1960_, 1, v_stx_1941_);
lean_closure_set(v___y_1960_, 2, v___x_1959_);
lean_closure_set(v___y_1960_, 3, v___x_1951_);
lean_closure_set(v___y_1960_, 4, v___x_1952_);
lean_closure_set(v___y_1960_, 5, v___x_1953_);
lean_closure_set(v___y_1960_, 6, v___f_1957_);
v___x_1961_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withSimpDiagnostics___boxed), 10, 1);
lean_closure_set(v___x_1961_, 0, v___y_1960_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___x_1961_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpTrace___boxed(lean_object* v_stx_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
lean_object* v_res_1974_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalSimpTrace(v_stx_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec(v_a_1972_);
lean_dec_ref(v_a_1971_);
lean_dec(v_a_1970_);
lean_dec_ref(v_a_1969_);
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
return v_res_1974_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2(lean_object* v___x_1975_, lean_object* v_as_1976_, lean_object* v_as_x27_1977_, lean_object* v_b_1978_, lean_object* v_a_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg(v___x_1975_, v_as_x27_1977_, v_b_1978_, v___y_1986_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___boxed(lean_object* v___x_1991_, lean_object* v_as_1992_, lean_object* v_as_x27_1993_, lean_object* v_b_1994_, lean_object* v_a_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_){
_start:
{
lean_object* v_res_2005_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2(v___x_1991_, v_as_1992_, v_as_x27_1993_, v_b_1994_, v_a_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_);
v_res_2005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2005_, 0, _res.v0);
}
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
lean_dec(v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v___y_1997_);
lean_dec_ref(v___y_1996_);
lean_dec(v_as_x27_1993_);
lean_dec(v_as_1992_);
lean_dec(v___x_1991_);
return v_res_2005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6(lean_object* v_00_u03b1_2006_, lean_object* v_ref_2007_, lean_object* v_msg_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___redArg(v_ref_2007_, v_msg_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b1_2020_, lean_object* v_ref_2021_, lean_object* v_msg_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_){
_start:
{
lean_object* v_res_2032_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6(v_00_u03b1_2020_, v_ref_2021_, v_msg_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
v_res_2032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2032_, 0, _res.v0);
}
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec(v_ref_2021_);
return v_res_2032_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10(lean_object* v_00_u03b1_2033_, lean_object* v_ref_2034_, lean_object* v_constName_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___redArg(v_ref_2034_, v_constName_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10___boxed(lean_object* v_00_u03b1_2047_, lean_object* v_ref_2048_, lean_object* v_constName_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
lean_object* v_res_2059_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10(v_00_u03b1_2047_, v_ref_2048_, v_constName_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec(v___y_2057_);
lean_dec_ref(v___y_2056_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v_ref_2048_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14(lean_object* v_00_u03b1_2060_, lean_object* v_msg_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___redArg(v_msg_2061_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14___boxed(lean_object* v_00_u03b1_2073_, lean_object* v_msg_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v_res_2084_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__2_spec__6_spec__14(v_00_u03b1_2073_, v_msg_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec(v___y_2082_);
lean_dec_ref(v___y_2081_);
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
return v_res_2084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8(lean_object* v_opt_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
return l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___redArg(v_opt_2085_, v___y_2092_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8___boxed(lean_object* v_opt_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_){
_start:
{
lean_object* v_res_2107_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__8(v_opt_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v_res_2107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2107_, 0, _res.v0);
}
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
lean_dec(v___y_2103_);
lean_dec_ref(v___y_2102_);
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2100_);
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec_ref(v_opt_2097_);
return v_res_2107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14(lean_object* v_00_u03b1_2108_, lean_object* v_ref_2109_, lean_object* v_msg_2110_, lean_object* v_declHint_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___redArg(v_ref_2109_, v_msg_2110_, v_declHint_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14___boxed(lean_object* v_00_u03b1_2123_, lean_object* v_ref_2124_, lean_object* v_msg_2125_, lean_object* v_declHint_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_){
_start:
{
lean_object* v_res_2136_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14(v_00_u03b1_2123_, v_ref_2124_, v_msg_2125_, v_declHint_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_);
v_res_2136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2136_, 0, _res.v0);
}
lean_dec(v___y_2134_);
lean_dec_ref(v___y_2133_);
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v_ref_2124_);
return v_res_2136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23(lean_object* v_msg_2137_, lean_object* v_declHint_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg(v_msg_2137_, v_declHint_2138_, v___y_2146_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___boxed(lean_object* v_msg_2150_, lean_object* v_declHint_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_res_2161_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23(v_msg_2150_, v_declHint_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_);
v_res_2161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2161_, 0, _res.v0);
}
lean_dec(v___y_2159_);
lean_dec_ref(v___y_2158_);
lean_dec(v___y_2157_);
lean_dec_ref(v___y_2156_);
lean_dec(v___y_2155_);
lean_dec_ref(v___y_2154_);
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
return v_res_2161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20(lean_object* v_ref_2162_, lean_object* v_msgData_2163_, uint8_t v_severity_2164_, uint8_t v_isSilent_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___redArg(v_ref_2162_, v_msgData_2163_, v_severity_2164_, v_isSilent_2165_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20___boxed(lean_object* v_ref_2177_, lean_object* v_msgData_2178_, lean_object* v_severity_2179_, lean_object* v_isSilent_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
uint8_t v_severity_boxed_2190_; uint8_t v_isSilent_boxed_2191_; lean_object* v_res_2192_; 
v_severity_boxed_2190_ = lean_unbox(v_severity_2179_);
v_isSilent_boxed_2191_ = lean_unbox(v_isSilent_2180_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__2_spec__6_spec__9_spec__14_spec__20(v_ref_2177_, v_msgData_2178_, v_severity_boxed_2190_, v_isSilent_boxed_2191_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_);
v_res_2192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2192_, 0, _res.v0);
}
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
lean_dec(v___y_2186_);
lean_dec_ref(v___y_2185_);
lean_dec(v___y_2184_);
lean_dec_ref(v___y_2183_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v_ref_2177_);
return v_res_2192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1(){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___x_2200_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2201_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___closed__1));
v___x_2202_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1));
v___x_2203_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalSimpTrace___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2200_, v___x_2201_, v___x_2202_, v___x_2203_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___boxed(lean_object* v_a_2206_){
_start:
{
lean_object* v_res_2207_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1();
v_res_2207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2207_, 0, _res.v0);
}
return v_res_2207_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3(){
_start:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2234_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___closed__1));
v___x_2235_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_2234_, v___x_2235_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___boxed(lean_object* v_a_2238_){
_start:
{
lean_object* v_res_2239_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3();
v_res_2239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2239_, 0, _res.v0);
}
return v_res_2239_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg(lean_object* v___x_2240_, lean_object* v_as_x27_2241_, lean_object* v_b_2242_, lean_object* v___y_2243_){
_start:
{
if (!lean_is_scalar(v_as_x27_2241_))
{
lean_object* v_head_2246_; lean_object* v_tail_2247_; lean_object* v_ref_2248_; uint8_t v___x_2249_; uint8_t v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v_head_2246_ = lean_ctor_get(v_as_x27_2241_, 0);
v_tail_2247_ = lean_ctor_get(v_as_x27_2241_, 1);
v_ref_2248_ = lean_ctor_get(v___y_2243_, 2);
v___x_2249_ = 1;
v___x_2250_ = 0;
v___x_2251_ = l_Lean_SourceInfo_fromRef(v_ref_2248_, v___x_2250_);
v___x_2252_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__1));
v___x_2253_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_2254_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
lean_inc(v___x_2251_);
v___x_2255_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2251_);
lean_ctor_set(v___x_2255_, 1, v___x_2253_);
lean_ctor_set(v___x_2255_, 2, v___x_2254_);
lean_inc(v_head_2246_);
v___x_2256_ = l_Lean_mkCIdentFrom(v___x_2240_, v_head_2246_, v___x_2249_);
lean_inc_ref(v___x_2255_);
v___x_2257_ = l_Lean_Syntax_node3(v___x_2251_, v___x_2252_, v___x_2255_, v___x_2255_, v___x_2256_);
v___x_2258_ = lean_array_push(v_b_2242_, v___x_2257_);
v_as_x27_2241_ = v_tail_2247_;
v_b_2242_ = v___x_2258_;
goto _start;
}
else
{
uint8_t v_tag_2245_; 
v_tag_2245_ = 0;
struct lean_results_1 _res = {v_b_2242_, v_tag_2245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg___boxed(lean_object* v___x_2261_, lean_object* v_as_x27_2262_, lean_object* v_b_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_){
_start:
{
lean_object* v_res_2266_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg(v___x_2261_, v_as_x27_2262_, v_b_2263_, v___y_2264_);
v_res_2266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2266_, 0, _res.v0);
}
lean_dec_ref(v___y_2264_);
lean_dec(v_as_x27_2262_);
lean_dec(v___x_2261_);
return v_res_2266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__1(lean_object* v_as_2267_, size_t v_sz_2268_, size_t v_i_2269_, lean_object* v_b_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
uint8_t v___x_2280_; 
v___x_2280_ = lean_usize_dec_lt(v_i_2269_, v_sz_2268_);
if (v___x_2280_ == 0)
{
uint8_t v_tag_2281_; 
v_tag_2281_ = 0;
struct lean_results_1 _res = {v_b_2270_, v_tag_2281_};
return _res;
}
else
{
lean_object* v_a_2282_; lean_object* v_name_2283_; lean_object* v___x_2284_; lean_object* v___y_2285_; uint8_t v___y_2286_; 
v_a_2282_ = lean_array_uget_borrowed(v_as_2267_, v_i_2269_);
v_name_2283_ = lean_ctor_get(v_a_2282_, 0);
lean_inc(v_name_2283_);
v___x_2284_ = l_Lean_mkIdent(v_name_2283_);
lean_inc(v___x_2284_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1(v___x_2284_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_);
v___y_2285_ = _res.v0;
v___y_2286_ = _res.v1;
}
if (v___y_2286_ == 0)
{
lean_object* v___y_2287_; uint8_t v___y_2288_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg(v___x_2284_, v___y_2285_, v_b_2270_, v___y_2277_);
v___y_2287_ = _res.v0;
v___y_2288_ = _res.v1;
}
lean_dec(v___y_2285_);
lean_dec(v___x_2284_);
if (v___y_2288_ == 0)
{
size_t v___x_2289_; size_t v___x_2290_; 
v___x_2289_ = ((size_t)1ULL);
v___x_2290_ = lean_usize_add(v_i_2269_, v___x_2289_);
v_i_2269_ = v___x_2290_;
v_b_2270_ = v___y_2287_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2287_, v___y_2288_};
return _res;
}
}
else
{
uint8_t v_tag_2293_; 
lean_dec(v___x_2284_);
lean_dec_ref(v_b_2270_);
v_tag_2293_ = 1;
struct lean_results_1 _res = {v___y_2285_, v_tag_2293_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__1___boxed(lean_object* v_as_2294_, lean_object* v_sz_2295_, lean_object* v_i_2296_, lean_object* v_b_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
size_t v_sz_boxed_2307_; size_t v_i_boxed_2308_; lean_object* v_res_2309_; 
v_sz_boxed_2307_ = lean_unbox_usize(v_sz_2295_);
lean_dec(v_sz_2295_);
v_i_boxed_2308_ = lean_unbox_usize(v_i_2296_);
lean_dec(v_i_2296_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__1(v_as_2294_, v_sz_boxed_2307_, v_i_boxed_2308_, v_b_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
v_res_2309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2309_, 0, _res.v0);
}
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
lean_dec(v___y_2301_);
lean_dec_ref(v___y_2300_);
lean_dec(v___y_2299_);
lean_dec_ref(v___y_2298_);
lean_dec_ref(v_as_2294_);
return v_res_2309_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0(void){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00__private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___at___00Lean_resolveGlobalConst___at___00Lean_Elab_Tactic_evalSimpTrace_spec__1_spec__1_spec__3_spec__10_spec__14_spec__19_spec__23___redArg___closed__0);
v___x_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2310_);
return v___x_2311_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2312_ = lean_unsigned_to_nat(0u);
v___x_2313_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0);
v___x_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2313_);
lean_ctor_set(v___x_2314_, 1, v___x_2312_);
return v___x_2314_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = lean_unsigned_to_nat(32u);
v___x_2316_ = lean_mk_empty_array_with_capacity(v___x_2315_);
v___x_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2316_);
return v___x_2317_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__3(void){
_start:
{
size_t v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2318_ = ((size_t)5ULL);
v___x_2319_ = lean_unsigned_to_nat(0u);
v___x_2320_ = lean_unsigned_to_nat(32u);
v___x_2321_ = lean_mk_empty_array_with_capacity(v___x_2320_);
v___x_2322_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__2, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__2_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__2);
v___x_2323_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
lean_ctor_set(v___x_2323_, 1, v___x_2321_);
lean_ctor_set(v___x_2323_, 2, v___x_2319_);
lean_ctor_set(v___x_2323_, 3, v___x_2319_);
lean_ctor_set_usize(v___x_2323_, 4, v___x_2318_);
return v___x_2323_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__4(void){
_start:
{
lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2324_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__3, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__3_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__3);
v___x_2325_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__0);
v___x_2326_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2325_);
lean_ctor_set(v___x_2326_, 1, v___x_2325_);
lean_ctor_set(v___x_2326_, 2, v___x_2325_);
lean_ctor_set(v___x_2326_, 3, v___x_2324_);
return v___x_2326_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2327_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__4, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__4_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__4);
v___x_2328_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__1, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__1_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__1);
v___x_2329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2329_, 0, v___x_2328_);
lean_ctor_set(v___x_2329_, 1, v___x_2327_);
return v___x_2329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1(uint8_t v___x_2338_, lean_object* v_stx_2339_, uint8_t v___x_2340_, lean_object* v___x_2341_, lean_object* v___x_2342_, lean_object* v___x_2343_, lean_object* v___f_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
if (v___x_2338_ == 0)
{
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_2356_; lean_object* v_tk_2357_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2426_; lean_object* v___y_2427_; uint8_t v___y_2428_; lean_object* v_stxForSuggestion_2429_; lean_object* v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2448_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; uint8_t v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v___y_2489_; lean_object* v___y_2490_; lean_object* v___y_2491_; uint8_t v___y_2492_; lean_object* v___y_2493_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; lean_object* v___y_2497_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2510_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v___y_2517_; lean_object* v___y_2518_; uint8_t v___y_2519_; lean_object* v___y_2520_; lean_object* v___y_2521_; lean_object* v___y_2522_; lean_object* v___y_2523_; lean_object* v___y_2524_; lean_object* v___y_2525_; lean_object* v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v___y_2529_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; uint8_t v___y_2551_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; uint8_t v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; uint8_t v___y_2606_; lean_object* v___y_2607_; lean_object* v___y_2608_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2626_; lean_object* v___y_2627_; lean_object* v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2630_; lean_object* v___y_2631_; lean_object* v___y_2632_; uint8_t v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; uint8_t v___y_2656_; lean_object* v___y_2657_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; lean_object* v___y_2666_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; uint8_t v___y_2681_; lean_object* v_stxForExecution_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; uint8_t v___y_2754_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2788_; uint8_t v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; uint8_t v___y_2818_; lean_object* v___y_2819_; lean_object* v___y_2820_; lean_object* v___y_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; uint8_t v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; lean_object* v___y_2880_; uint8_t v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; lean_object* v___y_2905_; uint8_t v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; uint8_t v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; uint8_t v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; uint8_t v___y_2986_; lean_object* v_argsArray_2987_; lean_object* v___y_2988_; lean_object* v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3053_; uint8_t v___y_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___y_3057_; lean_object* v___y_3058_; lean_object* v___y_3059_; lean_object* v___y_3060_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; uint8_t v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3101_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v___y_3105_; lean_object* v___y_3106_; lean_object* v___y_3107_; lean_object* v___y_3108_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v_args_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___x_3145_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v_o_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v_bang_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___x_3208_; uint8_t v___x_3209_; 
v___x_2356_ = lean_unsigned_to_nat(0u);
v_tk_2357_ = l_Lean_Syntax_getArg(v_stx_2339_, v___x_2356_);
v___x_3145_ = lean_unsigned_to_nat(1u);
v___x_3208_ = l_Lean_Syntax_getArg(v_stx_2339_, v___x_3145_);
v___x_3209_ = l_Lean_Syntax_isNone(v___x_3208_);
if (v___x_3209_ == 0)
{
uint8_t v___x_3210_; 
lean_inc(v___x_3208_);
v___x_3210_ = l_Lean_Syntax_matchesNull(v___x_3208_, v___x_3145_);
if (v___x_3210_ == 0)
{
lean_dec(v___x_3208_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_bang_3213_; lean_object* v___x_3214_; 
v_bang_3213_ = l_Lean_Syntax_getArg(v___x_3208_, v___x_2356_);
lean_dec(v___x_3208_);
v___x_3214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3214_, 0, v_bang_3213_);
v_bang_3177_ = v___x_3214_;
v___y_3178_ = v___y_2345_;
v___y_3179_ = v___y_2346_;
v___y_3180_ = v___y_2347_;
v___y_3181_ = v___y_2348_;
v___y_3182_ = v___y_2349_;
v___y_3183_ = v___y_2350_;
v___y_3184_ = v___y_2351_;
v___y_3185_ = v___y_2352_;
goto v___jp_3176_;
}
}
else
{
lean_object* v___x_3215_; 
lean_dec(v___x_3208_);
v___x_3215_ = lean_box(0);
v_bang_3177_ = v___x_3215_;
v___y_3178_ = v___y_2345_;
v___y_3179_ = v___y_2346_;
v___y_3180_ = v___y_2347_;
v___y_3181_ = v___y_2348_;
v___y_3182_ = v___y_2349_;
v___y_3183_ = v___y_2350_;
v___y_3184_ = v___y_2351_;
v___y_3185_ = v___y_2352_;
goto v___jp_3176_;
}
v___jp_2358_:
{
lean_object* v_usedTheorems_2365_; lean_object* v_diag_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2388_; 
v_usedTheorems_2365_ = lean_ctor_get(v___y_2359_, 0);
v_diag_2366_ = lean_ctor_get(v___y_2359_, 1);
v_isSharedCheck_2388_ = !lean_is_exclusive(v___y_2359_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2368_ = v___y_2359_;
v_isShared_2369_ = v_isSharedCheck_2388_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_diag_2366_);
lean_inc(v_usedTheorems_2365_);
lean_dec(v___y_2359_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2388_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___y_2370_; uint8_t v___y_2371_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpCallStx(v___y_2360_, v_usedTheorems_2365_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_);
v___y_2370_ = _res.v0;
v___y_2371_ = _res.v1;
}
lean_dec_ref(v_usedTheorems_2365_);
if (v___y_2371_ == 0)
{
lean_object* v_ref_2372_; lean_object* v___x_2373_; lean_object* v___x_2375_; 
v_ref_2372_ = lean_ctor_get(v___y_2363_, 2);
v___x_2373_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__1));
if (v_isShared_2369_ == 0)
{
lean_ctor_set(v___x_2368_, 1, v___y_2370_);
lean_ctor_set(v___x_2368_, 0, v___x_2373_);
v___x_2375_ = v___x_2368_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v___y_2370_);
v___x_2375_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; lean_object* v___x_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; 
v___x_2376_ = lean_box(0);
v___x_2377_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2375_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
lean_ctor_set(v___x_2377_, 2, v___x_2376_);
lean_ctor_set(v___x_2377_, 3, v___x_2376_);
lean_ctor_set(v___x_2377_, 4, v___x_2376_);
lean_ctor_set(v___x_2377_, 5, v___x_2376_);
lean_inc(v_ref_2372_);
v___x_2378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2378_, 0, v_ref_2372_);
v___x_2379_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__2));
v___x_2380_ = 4;
v___x_2381_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_2357_, v___x_2377_, v___x_2378_, v___x_2379_, v___x_2376_, v___x_2380_, v___x_2381_, v___y_2363_, v___y_2364_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
if (v___y_2383_ == 0)
{
uint8_t v_tag_2384_; 
lean_dec(v___y_2382_);
v_tag_2384_ = 0;
struct lean_results_1 _res = {v_diag_2366_, v_tag_2384_};
return _res;
}
else
{
uint8_t v_tag_2385_; 
lean_dec_ref(v_diag_2366_);
v_tag_2385_ = 1;
struct lean_results_1 _res = {v___y_2382_, v_tag_2385_};
return _res;
}
}
}
else
{
uint8_t v_tag_2387_; 
lean_del_object(v___x_2368_);
lean_dec_ref(v_diag_2366_);
lean_dec(v_tk_2357_);
v_tag_2387_ = 1;
struct lean_results_1 _res = {v___y_2370_, v_tag_2387_};
return _res;
}
}
}
v___jp_2389_:
{
lean_object* v___y_2398_; uint8_t v___y_2399_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2396_, v___y_2390_, v___y_2394_, v___y_2393_, v___y_2392_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
if (v___y_2399_ == 0)
{
lean_object* v___x_2400_; lean_object* v___y_2401_; uint8_t v___y_2402_; 
v___x_2400_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_simpAll(v___y_2398_, v___y_2397_, v___y_2391_, v___x_2400_, v___y_2390_, v___y_2394_, v___y_2393_, v___y_2392_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
if (v___y_2402_ == 0)
{
lean_object* v_fst_2403_; 
v_fst_2403_ = lean_ctor_get(v___y_2401_, 0);
if (!lean_is_scalar(v_fst_2403_))
{
lean_object* v_snd_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2421_; 
lean_inc_ref(v_fst_2403_);
v_snd_2409_ = lean_ctor_get(v___y_2401_, 1);
v_isSharedCheck_2421_ = !lean_is_exclusive(v___y_2401_);
if (v_isSharedCheck_2421_ == 0)
{
lean_object* v_unused_2422_; 
v_unused_2422_ = lean_ctor_get(v___y_2401_, 0);
lean_dec(v_unused_2422_);
v___x_2411_ = v___y_2401_;
v_isShared_2412_ = v_isSharedCheck_2421_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_snd_2409_);
lean_dec(v___y_2401_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2421_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v_val_2413_; lean_object* v___x_2414_; lean_object* v___x_2416_; 
v_val_2413_ = lean_ctor_get(v_fst_2403_, 0);
lean_inc(v_val_2413_);
lean_dec_ref_known(v_fst_2403_, 1);
v___x_2414_ = lean_box(0);
if (v_isShared_2412_ == 0)
{
lean_ctor_set_tag(v___x_2411_, 1);
lean_ctor_set(v___x_2411_, 1, v___x_2414_);
lean_ctor_set(v___x_2411_, 0, v_val_2413_);
v___x_2416_ = v___x_2411_;
goto v_reusejp_2415_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_val_2413_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v___x_2414_);
v___x_2416_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2415_;
}
v_reusejp_2415_:
{
lean_object* v___y_2417_; uint8_t v___y_2418_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2416_, v___y_2396_, v___y_2390_, v___y_2394_, v___y_2393_, v___y_2392_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_dec(v___y_2417_);
v___y_2359_ = v_snd_2409_;
v___y_2360_ = v___y_2395_;
v___y_2361_ = v___y_2390_;
v___y_2362_ = v___y_2394_;
v___y_2363_ = v___y_2393_;
v___y_2364_ = v___y_2392_;
goto v___jp_2358_;
}
else
{
uint8_t v_tag_2419_; 
lean_dec(v_snd_2409_);
lean_dec(v___y_2395_);
lean_dec(v_tk_2357_);
v_tag_2419_ = 1;
struct lean_results_1 _res = {v___y_2417_, v_tag_2419_};
return _res;
}
}
}
}
else
{
lean_object* v_snd_2404_; lean_object* v___x_2405_; lean_object* v___y_2406_; uint8_t v___y_2407_; 
v_snd_2404_ = lean_ctor_get(v___y_2401_, 1);
lean_inc(v_snd_2404_);
lean_dec(v___y_2401_);
v___x_2405_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2405_, v___y_2396_, v___y_2390_, v___y_2394_, v___y_2393_, v___y_2392_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
lean_dec(v___y_2406_);
v___y_2359_ = v_snd_2404_;
v___y_2360_ = v___y_2395_;
v___y_2361_ = v___y_2390_;
v___y_2362_ = v___y_2394_;
v___y_2363_ = v___y_2393_;
v___y_2364_ = v___y_2392_;
goto v___jp_2358_;
}
else
{
uint8_t v_tag_2408_; 
lean_dec(v_snd_2404_);
lean_dec(v___y_2395_);
lean_dec(v_tk_2357_);
v_tag_2408_ = 1;
struct lean_results_1 _res = {v___y_2406_, v_tag_2408_};
return _res;
}
}
}
else
{
uint8_t v_tag_2423_; 
lean_dec(v___y_2395_);
lean_dec(v_tk_2357_);
v_tag_2423_ = 1;
struct lean_results_1 _res = {v___y_2401_, v_tag_2423_};
return _res;
}
}
else
{
uint8_t v_tag_2424_; 
lean_dec_ref(v___y_2397_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2391_);
lean_dec(v_tk_2357_);
v_tag_2424_ = 1;
struct lean_results_1 _res = {v___y_2398_, v_tag_2424_};
return _res;
}
}
v___jp_2425_:
{
lean_object* v___x_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; 
v___x_2438_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__3));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpContext(v___y_2427_, v___x_2340_, v___y_2428_, v___x_2340_, v___x_2438_, v___y_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
lean_dec(v___y_2427_);
if (v___y_2440_ == 0)
{
if (!lean_is_scalar(v___y_2426_))
{
lean_object* v_ctx_2443_; lean_object* v_simprocs_2444_; lean_object* v___x_2445_; 
lean_dec_ref_known(v___y_2426_, 1);
v_ctx_2443_ = lean_ctor_get(v___y_2439_, 0);
lean_inc_ref(v_ctx_2443_);
v_simprocs_2444_ = lean_ctor_get(v___y_2439_, 1);
lean_inc_ref(v_simprocs_2444_);
lean_dec(v___y_2439_);
v___x_2445_ = l_Lean_Meta_Simp_Context_setAutoUnfold(v_ctx_2443_);
v___y_2390_ = v___y_2434_;
v___y_2391_ = v_simprocs_2444_;
v___y_2392_ = v___y_2437_;
v___y_2393_ = v___y_2436_;
v___y_2394_ = v___y_2435_;
v___y_2395_ = v_stxForSuggestion_2429_;
v___y_2396_ = v___y_2431_;
v___y_2397_ = v___x_2445_;
goto v___jp_2389_;
}
else
{
lean_object* v_ctx_2441_; lean_object* v_simprocs_2442_; 
v_ctx_2441_ = lean_ctor_get(v___y_2439_, 0);
lean_inc_ref(v_ctx_2441_);
v_simprocs_2442_ = lean_ctor_get(v___y_2439_, 1);
lean_inc_ref(v_simprocs_2442_);
lean_dec(v___y_2439_);
v___y_2390_ = v___y_2434_;
v___y_2391_ = v_simprocs_2442_;
v___y_2392_ = v___y_2437_;
v___y_2393_ = v___y_2436_;
v___y_2394_ = v___y_2435_;
v___y_2395_ = v_stxForSuggestion_2429_;
v___y_2396_ = v___y_2431_;
v___y_2397_ = v_ctx_2441_;
goto v___jp_2389_;
}
}
else
{
uint8_t v_tag_2446_; 
lean_dec(v_stxForSuggestion_2429_);
lean_dec(v___y_2426_);
lean_dec(v_tk_2357_);
v_tag_2446_ = 1;
struct lean_results_1 _res = {v___y_2439_, v_tag_2446_};
return _res;
}
}
v___jp_2447_:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
lean_inc_ref_n(v___y_2453_, 2);
v___x_2468_ = l_Array_append___redArg(v___y_2453_, v___y_2467_);
lean_dec_ref(v___y_2467_);
lean_inc_n(v___y_2465_, 3);
lean_inc_n(v___y_2454_, 5);
v___x_2469_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2469_, 0, v___y_2454_);
lean_ctor_set(v___x_2469_, 1, v___y_2465_);
lean_ctor_set(v___x_2469_, 2, v___x_2468_);
v___x_2470_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_2471_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___y_2454_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
v___x_2472_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_2473_ = l_Lean_Syntax_SepArray_ofElems(v___x_2472_, v___y_2455_);
lean_dec_ref(v___y_2455_);
v___x_2474_ = l_Array_append___redArg(v___y_2453_, v___x_2473_);
lean_dec_ref(v___x_2473_);
v___x_2475_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2475_, 0, v___y_2454_);
lean_ctor_set(v___x_2475_, 1, v___y_2465_);
lean_ctor_set(v___x_2475_, 2, v___x_2474_);
v___x_2476_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_2477_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___y_2454_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = l_Lean_Syntax_node3(v___y_2454_, v___y_2465_, v___x_2471_, v___x_2475_, v___x_2477_);
v___x_2479_ = l_Lean_Syntax_node5(v___y_2454_, v___y_2450_, v___y_2458_, v___y_2456_, v___y_2451_, v___x_2469_, v___x_2478_);
v___y_2426_ = v___y_2462_;
v___y_2427_ = v___y_2461_;
v___y_2428_ = v___y_2460_;
v_stxForSuggestion_2429_ = v___x_2479_;
v___y_2430_ = v___y_2466_;
v___y_2431_ = v___y_2452_;
v___y_2432_ = v___y_2459_;
v___y_2433_ = v___y_2463_;
v___y_2434_ = v___y_2449_;
v___y_2435_ = v___y_2457_;
v___y_2436_ = v___y_2464_;
v___y_2437_ = v___y_2448_;
goto v___jp_2425_;
}
v___jp_2480_:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; 
lean_inc_ref(v___y_2485_);
v___x_2501_ = l_Array_append___redArg(v___y_2485_, v___y_2500_);
lean_dec_ref(v___y_2500_);
lean_inc(v___y_2498_);
lean_inc(v___y_2486_);
v___x_2502_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2502_, 0, v___y_2486_);
lean_ctor_set(v___x_2502_, 1, v___y_2498_);
lean_ctor_set(v___x_2502_, 2, v___x_2501_);
if (lean_obj_tag(v___y_2493_) == 1)
{
lean_object* v_val_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v_val_2503_ = lean_ctor_get(v___y_2493_, 0);
lean_inc(v_val_2503_);
lean_dec_ref_known(v___y_2493_, 1);
v___x_2504_ = l_Lean_SourceInfo_fromRef(v_val_2503_, v___x_2340_);
lean_dec(v_val_2503_);
v___x_2505_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2506_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2504_);
lean_ctor_set(v___x_2506_, 1, v___x_2505_);
v___x_2507_ = l_Array_mkArray1___redArg(v___x_2506_);
v___y_2448_ = v___y_2481_;
v___y_2449_ = v___y_2482_;
v___y_2450_ = v___y_2483_;
v___y_2451_ = v___x_2502_;
v___y_2452_ = v___y_2484_;
v___y_2453_ = v___y_2485_;
v___y_2454_ = v___y_2486_;
v___y_2455_ = v___y_2487_;
v___y_2456_ = v___y_2488_;
v___y_2457_ = v___y_2489_;
v___y_2458_ = v___y_2490_;
v___y_2459_ = v___y_2491_;
v___y_2460_ = v___y_2492_;
v___y_2461_ = v___y_2495_;
v___y_2462_ = v___y_2494_;
v___y_2463_ = v___y_2496_;
v___y_2464_ = v___y_2497_;
v___y_2465_ = v___y_2498_;
v___y_2466_ = v___y_2499_;
v___y_2467_ = v___x_2507_;
goto v___jp_2447_;
}
else
{
lean_object* v___x_2508_; 
lean_dec(v___y_2493_);
v___x_2508_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2448_ = v___y_2481_;
v___y_2449_ = v___y_2482_;
v___y_2450_ = v___y_2483_;
v___y_2451_ = v___x_2502_;
v___y_2452_ = v___y_2484_;
v___y_2453_ = v___y_2485_;
v___y_2454_ = v___y_2486_;
v___y_2455_ = v___y_2487_;
v___y_2456_ = v___y_2488_;
v___y_2457_ = v___y_2489_;
v___y_2458_ = v___y_2490_;
v___y_2459_ = v___y_2491_;
v___y_2460_ = v___y_2492_;
v___y_2461_ = v___y_2495_;
v___y_2462_ = v___y_2494_;
v___y_2463_ = v___y_2496_;
v___y_2464_ = v___y_2497_;
v___y_2465_ = v___y_2498_;
v___y_2466_ = v___y_2499_;
v___y_2467_ = v___x_2508_;
goto v___jp_2447_;
}
}
v___jp_2509_:
{
lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; 
lean_inc_ref_n(v___y_2511_, 2);
v___x_2530_ = l_Array_append___redArg(v___y_2511_, v___y_2529_);
lean_dec_ref(v___y_2529_);
lean_inc_n(v___y_2525_, 3);
lean_inc_n(v___y_2527_, 5);
v___x_2531_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2531_, 0, v___y_2527_);
lean_ctor_set(v___x_2531_, 1, v___y_2525_);
lean_ctor_set(v___x_2531_, 2, v___x_2530_);
v___x_2532_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_2533_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2533_, 0, v___y_2527_);
lean_ctor_set(v___x_2533_, 1, v___x_2532_);
v___x_2534_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_2535_ = l_Lean_Syntax_SepArray_ofElems(v___x_2534_, v___y_2515_);
lean_dec_ref(v___y_2515_);
v___x_2536_ = l_Array_append___redArg(v___y_2511_, v___x_2535_);
lean_dec_ref(v___x_2535_);
v___x_2537_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2537_, 0, v___y_2527_);
lean_ctor_set(v___x_2537_, 1, v___y_2525_);
lean_ctor_set(v___x_2537_, 2, v___x_2536_);
v___x_2538_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_2539_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2539_, 0, v___y_2527_);
lean_ctor_set(v___x_2539_, 1, v___x_2538_);
v___x_2540_ = l_Lean_Syntax_node3(v___y_2527_, v___y_2525_, v___x_2533_, v___x_2537_, v___x_2539_);
v___x_2541_ = l_Lean_Syntax_node5(v___y_2527_, v___y_2522_, v___y_2524_, v___y_2516_, v___y_2513_, v___x_2531_, v___x_2540_);
v___y_2426_ = v___y_2521_;
v___y_2427_ = v___y_2520_;
v___y_2428_ = v___y_2519_;
v_stxForSuggestion_2429_ = v___x_2541_;
v___y_2430_ = v___y_2528_;
v___y_2431_ = v___y_2514_;
v___y_2432_ = v___y_2518_;
v___y_2433_ = v___y_2523_;
v___y_2434_ = v___y_2512_;
v___y_2435_ = v___y_2517_;
v___y_2436_ = v___y_2526_;
v___y_2437_ = v___y_2510_;
goto v___jp_2425_;
}
v___jp_2542_:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; 
lean_inc_ref(v___y_2543_);
v___x_2563_ = l_Array_append___redArg(v___y_2543_, v___y_2562_);
lean_dec_ref(v___y_2562_);
lean_inc(v___y_2558_);
lean_inc(v___y_2560_);
v___x_2564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2564_, 0, v___y_2560_);
lean_ctor_set(v___x_2564_, 1, v___y_2558_);
lean_ctor_set(v___x_2564_, 2, v___x_2563_);
if (lean_obj_tag(v___y_2552_) == 1)
{
lean_object* v_val_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
v_val_2565_ = lean_ctor_get(v___y_2552_, 0);
lean_inc(v_val_2565_);
lean_dec_ref_known(v___y_2552_, 1);
v___x_2566_ = l_Lean_SourceInfo_fromRef(v_val_2565_, v___x_2340_);
lean_dec(v_val_2565_);
v___x_2567_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2568_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2568_, 0, v___x_2566_);
lean_ctor_set(v___x_2568_, 1, v___x_2567_);
v___x_2569_ = l_Array_mkArray1___redArg(v___x_2568_);
v___y_2510_ = v___y_2544_;
v___y_2511_ = v___y_2543_;
v___y_2512_ = v___y_2545_;
v___y_2513_ = v___x_2564_;
v___y_2514_ = v___y_2546_;
v___y_2515_ = v___y_2547_;
v___y_2516_ = v___y_2548_;
v___y_2517_ = v___y_2549_;
v___y_2518_ = v___y_2550_;
v___y_2519_ = v___y_2551_;
v___y_2520_ = v___y_2555_;
v___y_2521_ = v___y_2554_;
v___y_2522_ = v___y_2553_;
v___y_2523_ = v___y_2556_;
v___y_2524_ = v___y_2557_;
v___y_2525_ = v___y_2558_;
v___y_2526_ = v___y_2559_;
v___y_2527_ = v___y_2560_;
v___y_2528_ = v___y_2561_;
v___y_2529_ = v___x_2569_;
goto v___jp_2509_;
}
else
{
lean_object* v___x_2570_; 
lean_dec(v___y_2552_);
v___x_2570_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2510_ = v___y_2544_;
v___y_2511_ = v___y_2543_;
v___y_2512_ = v___y_2545_;
v___y_2513_ = v___x_2564_;
v___y_2514_ = v___y_2546_;
v___y_2515_ = v___y_2547_;
v___y_2516_ = v___y_2548_;
v___y_2517_ = v___y_2549_;
v___y_2518_ = v___y_2550_;
v___y_2519_ = v___y_2551_;
v___y_2520_ = v___y_2555_;
v___y_2521_ = v___y_2554_;
v___y_2522_ = v___y_2553_;
v___y_2523_ = v___y_2556_;
v___y_2524_ = v___y_2557_;
v___y_2525_ = v___y_2558_;
v___y_2526_ = v___y_2559_;
v___y_2527_ = v___y_2560_;
v___y_2528_ = v___y_2561_;
v___y_2529_ = v___x_2570_;
goto v___jp_2509_;
}
}
v___jp_2571_:
{
lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; 
lean_inc_ref_n(v___y_2574_, 2);
v___x_2591_ = l_Array_append___redArg(v___y_2574_, v___y_2590_);
lean_dec_ref(v___y_2590_);
lean_inc_n(v___y_2577_, 2);
lean_inc_n(v___y_2575_, 2);
v___x_2592_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2592_, 0, v___y_2575_);
lean_ctor_set(v___x_2592_, 1, v___y_2577_);
lean_ctor_set(v___x_2592_, 2, v___x_2591_);
v___x_2593_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2593_, 0, v___y_2575_);
lean_ctor_set(v___x_2593_, 1, v___y_2577_);
lean_ctor_set(v___x_2593_, 2, v___y_2574_);
v___x_2594_ = l_Lean_Syntax_node5(v___y_2575_, v___y_2580_, v___y_2588_, v___y_2579_, v___y_2578_, v___x_2592_, v___x_2593_);
v___y_2426_ = v___y_2585_;
v___y_2427_ = v___y_2584_;
v___y_2428_ = v___y_2583_;
v_stxForSuggestion_2429_ = v___x_2594_;
v___y_2430_ = v___y_2589_;
v___y_2431_ = v___y_2576_;
v___y_2432_ = v___y_2582_;
v___y_2433_ = v___y_2586_;
v___y_2434_ = v___y_2573_;
v___y_2435_ = v___y_2581_;
v___y_2436_ = v___y_2587_;
v___y_2437_ = v___y_2572_;
goto v___jp_2425_;
}
v___jp_2595_:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; 
lean_inc_ref(v___y_2598_);
v___x_2615_ = l_Array_append___redArg(v___y_2598_, v___y_2614_);
lean_dec_ref(v___y_2614_);
lean_inc(v___y_2601_);
lean_inc(v___y_2599_);
v___x_2616_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2616_, 0, v___y_2599_);
lean_ctor_set(v___x_2616_, 1, v___y_2601_);
lean_ctor_set(v___x_2616_, 2, v___x_2615_);
if (lean_obj_tag(v___y_2607_) == 1)
{
lean_object* v_val_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v_val_2617_ = lean_ctor_get(v___y_2607_, 0);
lean_inc(v_val_2617_);
lean_dec_ref_known(v___y_2607_, 1);
v___x_2618_ = l_Lean_SourceInfo_fromRef(v_val_2617_, v___x_2340_);
lean_dec(v_val_2617_);
v___x_2619_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2620_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2618_);
lean_ctor_set(v___x_2620_, 1, v___x_2619_);
v___x_2621_ = l_Array_mkArray1___redArg(v___x_2620_);
v___y_2572_ = v___y_2596_;
v___y_2573_ = v___y_2597_;
v___y_2574_ = v___y_2598_;
v___y_2575_ = v___y_2599_;
v___y_2576_ = v___y_2600_;
v___y_2577_ = v___y_2601_;
v___y_2578_ = v___x_2616_;
v___y_2579_ = v___y_2602_;
v___y_2580_ = v___y_2603_;
v___y_2581_ = v___y_2604_;
v___y_2582_ = v___y_2605_;
v___y_2583_ = v___y_2606_;
v___y_2584_ = v___y_2609_;
v___y_2585_ = v___y_2608_;
v___y_2586_ = v___y_2610_;
v___y_2587_ = v___y_2611_;
v___y_2588_ = v___y_2612_;
v___y_2589_ = v___y_2613_;
v___y_2590_ = v___x_2621_;
goto v___jp_2571_;
}
else
{
lean_object* v___x_2622_; 
lean_dec(v___y_2607_);
v___x_2622_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2572_ = v___y_2596_;
v___y_2573_ = v___y_2597_;
v___y_2574_ = v___y_2598_;
v___y_2575_ = v___y_2599_;
v___y_2576_ = v___y_2600_;
v___y_2577_ = v___y_2601_;
v___y_2578_ = v___x_2616_;
v___y_2579_ = v___y_2602_;
v___y_2580_ = v___y_2603_;
v___y_2581_ = v___y_2604_;
v___y_2582_ = v___y_2605_;
v___y_2583_ = v___y_2606_;
v___y_2584_ = v___y_2609_;
v___y_2585_ = v___y_2608_;
v___y_2586_ = v___y_2610_;
v___y_2587_ = v___y_2611_;
v___y_2588_ = v___y_2612_;
v___y_2589_ = v___y_2613_;
v___y_2590_ = v___x_2622_;
goto v___jp_2571_;
}
}
v___jp_2623_:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; 
lean_inc_ref_n(v___y_2629_, 2);
v___x_2643_ = l_Array_append___redArg(v___y_2629_, v___y_2642_);
lean_dec_ref(v___y_2642_);
lean_inc_n(v___y_2634_, 2);
lean_inc_n(v___y_2628_, 2);
v___x_2644_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2644_, 0, v___y_2628_);
lean_ctor_set(v___x_2644_, 1, v___y_2634_);
lean_ctor_set(v___x_2644_, 2, v___x_2643_);
v___x_2645_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2645_, 0, v___y_2628_);
lean_ctor_set(v___x_2645_, 1, v___y_2634_);
lean_ctor_set(v___x_2645_, 2, v___y_2629_);
v___x_2646_ = l_Lean_Syntax_node5(v___y_2628_, v___y_2638_, v___y_2639_, v___y_2627_, v___y_2631_, v___x_2644_, v___x_2645_);
v___y_2426_ = v___y_2636_;
v___y_2427_ = v___y_2635_;
v___y_2428_ = v___y_2633_;
v_stxForSuggestion_2429_ = v___x_2646_;
v___y_2430_ = v___y_2641_;
v___y_2431_ = v___y_2626_;
v___y_2432_ = v___y_2632_;
v___y_2433_ = v___y_2637_;
v___y_2434_ = v___y_2625_;
v___y_2435_ = v___y_2630_;
v___y_2436_ = v___y_2640_;
v___y_2437_ = v___y_2624_;
goto v___jp_2425_;
}
v___jp_2647_:
{
lean_object* v___x_2667_; lean_object* v___x_2668_; 
lean_inc_ref(v___y_2653_);
v___x_2667_ = l_Array_append___redArg(v___y_2653_, v___y_2666_);
lean_dec_ref(v___y_2666_);
lean_inc(v___y_2657_);
lean_inc(v___y_2652_);
v___x_2668_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2668_, 0, v___y_2652_);
lean_ctor_set(v___x_2668_, 1, v___y_2657_);
lean_ctor_set(v___x_2668_, 2, v___x_2667_);
if (lean_obj_tag(v___y_2658_) == 1)
{
lean_object* v_val_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; 
v_val_2669_ = lean_ctor_get(v___y_2658_, 0);
lean_inc(v_val_2669_);
lean_dec_ref_known(v___y_2658_, 1);
v___x_2670_ = l_Lean_SourceInfo_fromRef(v_val_2669_, v___x_2340_);
lean_dec(v_val_2669_);
v___x_2671_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2672_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2670_);
lean_ctor_set(v___x_2672_, 1, v___x_2671_);
v___x_2673_ = l_Array_mkArray1___redArg(v___x_2672_);
v___y_2624_ = v___y_2648_;
v___y_2625_ = v___y_2649_;
v___y_2626_ = v___y_2650_;
v___y_2627_ = v___y_2651_;
v___y_2628_ = v___y_2652_;
v___y_2629_ = v___y_2653_;
v___y_2630_ = v___y_2654_;
v___y_2631_ = v___x_2668_;
v___y_2632_ = v___y_2655_;
v___y_2633_ = v___y_2656_;
v___y_2634_ = v___y_2657_;
v___y_2635_ = v___y_2659_;
v___y_2636_ = v___y_2660_;
v___y_2637_ = v___y_2661_;
v___y_2638_ = v___y_2663_;
v___y_2639_ = v___y_2662_;
v___y_2640_ = v___y_2664_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___x_2673_;
goto v___jp_2623_;
}
else
{
lean_object* v___x_2674_; 
lean_dec(v___y_2658_);
v___x_2674_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2624_ = v___y_2648_;
v___y_2625_ = v___y_2649_;
v___y_2626_ = v___y_2650_;
v___y_2627_ = v___y_2651_;
v___y_2628_ = v___y_2652_;
v___y_2629_ = v___y_2653_;
v___y_2630_ = v___y_2654_;
v___y_2631_ = v___x_2668_;
v___y_2632_ = v___y_2655_;
v___y_2633_ = v___y_2656_;
v___y_2634_ = v___y_2657_;
v___y_2635_ = v___y_2659_;
v___y_2636_ = v___y_2660_;
v___y_2637_ = v___y_2661_;
v___y_2638_ = v___y_2663_;
v___y_2639_ = v___y_2662_;
v___y_2640_ = v___y_2664_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___x_2674_;
goto v___jp_2623_;
}
}
v___jp_2675_:
{
lean_object* v___y_2691_; uint8_t v___y_2692_; lean_object* v___x_2693_; uint8_t v___x_2694_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg(v___y_2676_);
v___y_2691_ = _res.v0;
v___y_2692_ = _res.v1;
}
v___x_2693_ = lean_array_get_size(v___y_2679_);
v___x_2694_ = lean_nat_dec_eq(v___x_2693_, v___x_2356_);
if (v___x_2694_ == 0)
{
if (!lean_is_scalar(v___y_2680_))
{
lean_object* v_ref_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; 
v_ref_2707_ = lean_ctor_get(v___y_2689_, 2);
v___x_2708_ = l_Lean_SourceInfo_fromRef(v_ref_2707_, v___x_2694_);
v___x_2709_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8));
v___x_2710_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_2709_);
v___x_2711_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_2712_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9));
v___x_2713_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2711_);
lean_ctor_set(v___x_2713_, 1, v___x_2712_);
v___x_2714_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_2715_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2677_) == 1)
{
lean_object* v_val_2716_; lean_object* v___x_2717_; 
v_val_2716_ = lean_ctor_get(v___y_2677_, 0);
lean_inc(v_val_2716_);
lean_dec_ref_known(v___y_2677_, 1);
v___x_2717_ = l_Array_mkArray1___redArg(v_val_2716_);
v___y_2543_ = v___x_2715_;
v___y_2544_ = v___y_2690_;
v___y_2545_ = v___y_2687_;
v___y_2546_ = v___y_2684_;
v___y_2547_ = v___y_2679_;
v___y_2548_ = v___y_2691_;
v___y_2549_ = v___y_2688_;
v___y_2550_ = v___y_2685_;
v___y_2551_ = v___y_2681_;
v___y_2552_ = v___y_2678_;
v___y_2553_ = v___x_2710_;
v___y_2554_ = v___y_2680_;
v___y_2555_ = v_stxForExecution_2682_;
v___y_2556_ = v___y_2686_;
v___y_2557_ = v___x_2713_;
v___y_2558_ = v___x_2714_;
v___y_2559_ = v___y_2689_;
v___y_2560_ = v___x_2708_;
v___y_2561_ = v___y_2683_;
v___y_2562_ = v___x_2717_;
goto v___jp_2542_;
}
else
{
lean_object* v___x_2718_; 
lean_dec(v___y_2677_);
v___x_2718_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2543_ = v___x_2715_;
v___y_2544_ = v___y_2690_;
v___y_2545_ = v___y_2687_;
v___y_2546_ = v___y_2684_;
v___y_2547_ = v___y_2679_;
v___y_2548_ = v___y_2691_;
v___y_2549_ = v___y_2688_;
v___y_2550_ = v___y_2685_;
v___y_2551_ = v___y_2681_;
v___y_2552_ = v___y_2678_;
v___y_2553_ = v___x_2710_;
v___y_2554_ = v___y_2680_;
v___y_2555_ = v_stxForExecution_2682_;
v___y_2556_ = v___y_2686_;
v___y_2557_ = v___x_2713_;
v___y_2558_ = v___x_2714_;
v___y_2559_ = v___y_2689_;
v___y_2560_ = v___x_2708_;
v___y_2561_ = v___y_2683_;
v___y_2562_ = v___x_2718_;
goto v___jp_2542_;
}
}
else
{
lean_object* v_ref_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v_ref_2695_ = lean_ctor_get(v___y_2689_, 2);
v___x_2696_ = l_Lean_SourceInfo_fromRef(v_ref_2695_, v___x_2694_);
v___x_2697_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6));
v___x_2698_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_2697_);
v___x_2699_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_2700_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7));
v___x_2701_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2699_);
lean_ctor_set(v___x_2701_, 1, v___x_2700_);
v___x_2702_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_2703_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2677_) == 1)
{
lean_object* v_val_2704_; lean_object* v___x_2705_; 
v_val_2704_ = lean_ctor_get(v___y_2677_, 0);
lean_inc(v_val_2704_);
lean_dec_ref_known(v___y_2677_, 1);
v___x_2705_ = l_Array_mkArray1___redArg(v_val_2704_);
v___y_2481_ = v___y_2690_;
v___y_2482_ = v___y_2687_;
v___y_2483_ = v___x_2698_;
v___y_2484_ = v___y_2684_;
v___y_2485_ = v___x_2703_;
v___y_2486_ = v___x_2696_;
v___y_2487_ = v___y_2679_;
v___y_2488_ = v___y_2691_;
v___y_2489_ = v___y_2688_;
v___y_2490_ = v___x_2701_;
v___y_2491_ = v___y_2685_;
v___y_2492_ = v___y_2681_;
v___y_2493_ = v___y_2678_;
v___y_2494_ = v___y_2680_;
v___y_2495_ = v_stxForExecution_2682_;
v___y_2496_ = v___y_2686_;
v___y_2497_ = v___y_2689_;
v___y_2498_ = v___x_2702_;
v___y_2499_ = v___y_2683_;
v___y_2500_ = v___x_2705_;
goto v___jp_2480_;
}
else
{
lean_object* v___x_2706_; 
lean_dec(v___y_2677_);
v___x_2706_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2481_ = v___y_2690_;
v___y_2482_ = v___y_2687_;
v___y_2483_ = v___x_2698_;
v___y_2484_ = v___y_2684_;
v___y_2485_ = v___x_2703_;
v___y_2486_ = v___x_2696_;
v___y_2487_ = v___y_2679_;
v___y_2488_ = v___y_2691_;
v___y_2489_ = v___y_2688_;
v___y_2490_ = v___x_2701_;
v___y_2491_ = v___y_2685_;
v___y_2492_ = v___y_2681_;
v___y_2493_ = v___y_2678_;
v___y_2494_ = v___y_2680_;
v___y_2495_ = v_stxForExecution_2682_;
v___y_2496_ = v___y_2686_;
v___y_2497_ = v___y_2689_;
v___y_2498_ = v___x_2702_;
v___y_2499_ = v___y_2683_;
v___y_2500_ = v___x_2706_;
goto v___jp_2480_;
}
}
}
else
{
lean_dec_ref(v___y_2679_);
if (!lean_is_scalar(v___y_2680_))
{
lean_object* v_ref_2732_; uint8_t v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v_ref_2732_ = lean_ctor_get(v___y_2689_, 2);
v___x_2733_ = 0;
v___x_2734_ = l_Lean_SourceInfo_fromRef(v_ref_2732_, v___x_2733_);
v___x_2735_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8));
v___x_2736_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_2735_);
v___x_2737_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_2738_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9));
v___x_2739_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2737_);
lean_ctor_set(v___x_2739_, 1, v___x_2738_);
v___x_2740_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_2741_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2677_) == 1)
{
lean_object* v_val_2742_; lean_object* v___x_2743_; 
v_val_2742_ = lean_ctor_get(v___y_2677_, 0);
lean_inc(v_val_2742_);
lean_dec_ref_known(v___y_2677_, 1);
v___x_2743_ = l_Array_mkArray1___redArg(v_val_2742_);
v___y_2648_ = v___y_2690_;
v___y_2649_ = v___y_2687_;
v___y_2650_ = v___y_2684_;
v___y_2651_ = v___y_2691_;
v___y_2652_ = v___x_2734_;
v___y_2653_ = v___x_2741_;
v___y_2654_ = v___y_2688_;
v___y_2655_ = v___y_2685_;
v___y_2656_ = v___y_2681_;
v___y_2657_ = v___x_2740_;
v___y_2658_ = v___y_2678_;
v___y_2659_ = v_stxForExecution_2682_;
v___y_2660_ = v___y_2680_;
v___y_2661_ = v___y_2686_;
v___y_2662_ = v___x_2739_;
v___y_2663_ = v___x_2736_;
v___y_2664_ = v___y_2689_;
v___y_2665_ = v___y_2683_;
v___y_2666_ = v___x_2743_;
goto v___jp_2647_;
}
else
{
lean_object* v___x_2744_; 
lean_dec(v___y_2677_);
v___x_2744_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2648_ = v___y_2690_;
v___y_2649_ = v___y_2687_;
v___y_2650_ = v___y_2684_;
v___y_2651_ = v___y_2691_;
v___y_2652_ = v___x_2734_;
v___y_2653_ = v___x_2741_;
v___y_2654_ = v___y_2688_;
v___y_2655_ = v___y_2685_;
v___y_2656_ = v___y_2681_;
v___y_2657_ = v___x_2740_;
v___y_2658_ = v___y_2678_;
v___y_2659_ = v_stxForExecution_2682_;
v___y_2660_ = v___y_2680_;
v___y_2661_ = v___y_2686_;
v___y_2662_ = v___x_2739_;
v___y_2663_ = v___x_2736_;
v___y_2664_ = v___y_2689_;
v___y_2665_ = v___y_2683_;
v___y_2666_ = v___x_2744_;
goto v___jp_2647_;
}
}
else
{
lean_object* v_ref_2719_; uint8_t v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
v_ref_2719_ = lean_ctor_get(v___y_2689_, 2);
v___x_2720_ = 0;
v___x_2721_ = l_Lean_SourceInfo_fromRef(v_ref_2719_, v___x_2720_);
v___x_2722_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6));
v___x_2723_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_2722_);
v___x_2724_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_2725_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7));
v___x_2726_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2726_, 0, v___x_2724_);
lean_ctor_set(v___x_2726_, 1, v___x_2725_);
v___x_2727_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_2728_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2677_) == 1)
{
lean_object* v_val_2729_; lean_object* v___x_2730_; 
v_val_2729_ = lean_ctor_get(v___y_2677_, 0);
lean_inc(v_val_2729_);
lean_dec_ref_known(v___y_2677_, 1);
v___x_2730_ = l_Array_mkArray1___redArg(v_val_2729_);
v___y_2596_ = v___y_2690_;
v___y_2597_ = v___y_2687_;
v___y_2598_ = v___x_2728_;
v___y_2599_ = v___x_2721_;
v___y_2600_ = v___y_2684_;
v___y_2601_ = v___x_2727_;
v___y_2602_ = v___y_2691_;
v___y_2603_ = v___x_2723_;
v___y_2604_ = v___y_2688_;
v___y_2605_ = v___y_2685_;
v___y_2606_ = v___y_2681_;
v___y_2607_ = v___y_2678_;
v___y_2608_ = v___y_2680_;
v___y_2609_ = v_stxForExecution_2682_;
v___y_2610_ = v___y_2686_;
v___y_2611_ = v___y_2689_;
v___y_2612_ = v___x_2726_;
v___y_2613_ = v___y_2683_;
v___y_2614_ = v___x_2730_;
goto v___jp_2595_;
}
else
{
lean_object* v___x_2731_; 
lean_dec(v___y_2677_);
v___x_2731_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2596_ = v___y_2690_;
v___y_2597_ = v___y_2687_;
v___y_2598_ = v___x_2728_;
v___y_2599_ = v___x_2721_;
v___y_2600_ = v___y_2684_;
v___y_2601_ = v___x_2727_;
v___y_2602_ = v___y_2691_;
v___y_2603_ = v___x_2723_;
v___y_2604_ = v___y_2688_;
v___y_2605_ = v___y_2685_;
v___y_2606_ = v___y_2681_;
v___y_2607_ = v___y_2678_;
v___y_2608_ = v___y_2680_;
v___y_2609_ = v_stxForExecution_2682_;
v___y_2610_ = v___y_2686_;
v___y_2611_ = v___y_2689_;
v___y_2612_ = v___x_2726_;
v___y_2613_ = v___y_2683_;
v___y_2614_ = v___x_2731_;
goto v___jp_2595_;
}
}
}
}
v___jp_2745_:
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; 
lean_inc_ref_n(v___y_2764_, 2);
v___x_2767_ = l_Array_append___redArg(v___y_2764_, v___y_2766_);
lean_dec_ref(v___y_2766_);
lean_inc_n(v___y_2755_, 3);
lean_inc_n(v___y_2746_, 5);
v___x_2768_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2768_, 0, v___y_2746_);
lean_ctor_set(v___x_2768_, 1, v___y_2755_);
lean_ctor_set(v___x_2768_, 2, v___x_2767_);
v___x_2769_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_2770_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2770_, 0, v___y_2746_);
lean_ctor_set(v___x_2770_, 1, v___x_2769_);
v___x_2771_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_2772_ = l_Lean_Syntax_SepArray_ofElems(v___x_2771_, v___y_2750_);
v___x_2773_ = l_Array_append___redArg(v___y_2764_, v___x_2772_);
lean_dec_ref(v___x_2772_);
v___x_2774_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2774_, 0, v___y_2746_);
lean_ctor_set(v___x_2774_, 1, v___y_2755_);
lean_ctor_set(v___x_2774_, 2, v___x_2773_);
v___x_2775_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_2776_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2776_, 0, v___y_2746_);
lean_ctor_set(v___x_2776_, 1, v___x_2775_);
v___x_2777_ = l_Lean_Syntax_node3(v___y_2746_, v___y_2755_, v___x_2770_, v___x_2774_, v___x_2776_);
lean_inc(v___y_2758_);
v___x_2778_ = l_Lean_Syntax_node5(v___y_2746_, v___y_2751_, v___y_2759_, v___y_2758_, v___y_2763_, v___x_2768_, v___x_2777_);
v___y_2676_ = v___y_2758_;
v___y_2677_ = v___y_2749_;
v___y_2678_ = v___y_2762_;
v___y_2679_ = v___y_2750_;
v___y_2680_ = v___y_2761_;
v___y_2681_ = v___y_2754_;
v_stxForExecution_2682_ = v___x_2778_;
v___y_2683_ = v___y_2760_;
v___y_2684_ = v___y_2756_;
v___y_2685_ = v___y_2752_;
v___y_2686_ = v___y_2757_;
v___y_2687_ = v___y_2753_;
v___y_2688_ = v___y_2765_;
v___y_2689_ = v___y_2748_;
v___y_2690_ = v___y_2747_;
goto v___jp_2675_;
}
v___jp_2779_:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
lean_inc_ref(v___y_2797_);
v___x_2800_ = l_Array_append___redArg(v___y_2797_, v___y_2799_);
lean_dec_ref(v___y_2799_);
lean_inc(v___y_2788_);
lean_inc(v___y_2780_);
v___x_2801_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2801_, 0, v___y_2780_);
lean_ctor_set(v___x_2801_, 1, v___y_2788_);
lean_ctor_set(v___x_2801_, 2, v___x_2800_);
if (lean_obj_tag(v___y_2795_) == 1)
{
lean_object* v_val_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; 
v_val_2802_ = lean_ctor_get(v___y_2795_, 0);
v___x_2803_ = l_Lean_SourceInfo_fromRef(v_val_2802_, v___x_2340_);
v___x_2804_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2805_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2805_, 0, v___x_2803_);
lean_ctor_set(v___x_2805_, 1, v___x_2804_);
v___x_2806_ = l_Array_mkArray1___redArg(v___x_2805_);
v___y_2746_ = v___y_2780_;
v___y_2747_ = v___y_2781_;
v___y_2748_ = v___y_2782_;
v___y_2749_ = v___y_2783_;
v___y_2750_ = v___y_2784_;
v___y_2751_ = v___y_2785_;
v___y_2752_ = v___y_2786_;
v___y_2753_ = v___y_2787_;
v___y_2754_ = v___y_2789_;
v___y_2755_ = v___y_2788_;
v___y_2756_ = v___y_2790_;
v___y_2757_ = v___y_2791_;
v___y_2758_ = v___y_2792_;
v___y_2759_ = v___y_2794_;
v___y_2760_ = v___y_2793_;
v___y_2761_ = v___y_2796_;
v___y_2762_ = v___y_2795_;
v___y_2763_ = v___x_2801_;
v___y_2764_ = v___y_2797_;
v___y_2765_ = v___y_2798_;
v___y_2766_ = v___x_2806_;
goto v___jp_2745_;
}
else
{
lean_object* v___x_2807_; 
v___x_2807_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2746_ = v___y_2780_;
v___y_2747_ = v___y_2781_;
v___y_2748_ = v___y_2782_;
v___y_2749_ = v___y_2783_;
v___y_2750_ = v___y_2784_;
v___y_2751_ = v___y_2785_;
v___y_2752_ = v___y_2786_;
v___y_2753_ = v___y_2787_;
v___y_2754_ = v___y_2789_;
v___y_2755_ = v___y_2788_;
v___y_2756_ = v___y_2790_;
v___y_2757_ = v___y_2791_;
v___y_2758_ = v___y_2792_;
v___y_2759_ = v___y_2794_;
v___y_2760_ = v___y_2793_;
v___y_2761_ = v___y_2796_;
v___y_2762_ = v___y_2795_;
v___y_2763_ = v___x_2801_;
v___y_2764_ = v___y_2797_;
v___y_2765_ = v___y_2798_;
v___y_2766_ = v___x_2807_;
goto v___jp_2745_;
}
}
v___jp_2808_:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
lean_inc_ref_n(v___y_2827_, 2);
v___x_2830_ = l_Array_append___redArg(v___y_2827_, v___y_2829_);
lean_dec_ref(v___y_2829_);
lean_inc_n(v___y_2812_, 3);
lean_inc_n(v___y_2822_, 5);
v___x_2831_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2831_, 0, v___y_2822_);
lean_ctor_set(v___x_2831_, 1, v___y_2812_);
lean_ctor_set(v___x_2831_, 2, v___x_2830_);
v___x_2832_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
v___x_2833_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2833_, 0, v___y_2822_);
lean_ctor_set(v___x_2833_, 1, v___x_2832_);
v___x_2834_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__5));
v___x_2835_ = l_Lean_Syntax_SepArray_ofElems(v___x_2834_, v___y_2814_);
v___x_2836_ = l_Array_append___redArg(v___y_2827_, v___x_2835_);
lean_dec_ref(v___x_2835_);
v___x_2837_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2837_, 0, v___y_2822_);
lean_ctor_set(v___x_2837_, 1, v___y_2812_);
lean_ctor_set(v___x_2837_, 2, v___x_2836_);
v___x_2838_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_2839_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___y_2822_);
lean_ctor_set(v___x_2839_, 1, v___x_2838_);
v___x_2840_ = l_Lean_Syntax_node3(v___y_2822_, v___y_2812_, v___x_2833_, v___x_2837_, v___x_2839_);
lean_inc(v___y_2821_);
v___x_2841_ = l_Lean_Syntax_node5(v___y_2822_, v___y_2823_, v___y_2809_, v___y_2821_, v___y_2815_, v___x_2831_, v___x_2840_);
v___y_2676_ = v___y_2821_;
v___y_2677_ = v___y_2813_;
v___y_2678_ = v___y_2826_;
v___y_2679_ = v___y_2814_;
v___y_2680_ = v___y_2825_;
v___y_2681_ = v___y_2818_;
v_stxForExecution_2682_ = v___x_2841_;
v___y_2683_ = v___y_2824_;
v___y_2684_ = v___y_2819_;
v___y_2685_ = v___y_2816_;
v___y_2686_ = v___y_2820_;
v___y_2687_ = v___y_2817_;
v___y_2688_ = v___y_2828_;
v___y_2689_ = v___y_2811_;
v___y_2690_ = v___y_2810_;
goto v___jp_2675_;
}
v___jp_2842_:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; 
lean_inc_ref(v___y_2860_);
v___x_2863_ = l_Array_append___redArg(v___y_2860_, v___y_2862_);
lean_dec_ref(v___y_2862_);
lean_inc(v___y_2845_);
lean_inc(v___y_2855_);
v___x_2864_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2864_, 0, v___y_2855_);
lean_ctor_set(v___x_2864_, 1, v___y_2845_);
lean_ctor_set(v___x_2864_, 2, v___x_2863_);
if (lean_obj_tag(v___y_2858_) == 1)
{
lean_object* v_val_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; 
v_val_2865_ = lean_ctor_get(v___y_2858_, 0);
v___x_2866_ = l_Lean_SourceInfo_fromRef(v_val_2865_, v___x_2340_);
v___x_2867_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2868_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2868_, 0, v___x_2866_);
lean_ctor_set(v___x_2868_, 1, v___x_2867_);
v___x_2869_ = l_Array_mkArray1___redArg(v___x_2868_);
v___y_2809_ = v___y_2843_;
v___y_2810_ = v___y_2844_;
v___y_2811_ = v___y_2846_;
v___y_2812_ = v___y_2845_;
v___y_2813_ = v___y_2847_;
v___y_2814_ = v___y_2848_;
v___y_2815_ = v___x_2864_;
v___y_2816_ = v___y_2849_;
v___y_2817_ = v___y_2850_;
v___y_2818_ = v___y_2851_;
v___y_2819_ = v___y_2852_;
v___y_2820_ = v___y_2853_;
v___y_2821_ = v___y_2854_;
v___y_2822_ = v___y_2855_;
v___y_2823_ = v___y_2857_;
v___y_2824_ = v___y_2856_;
v___y_2825_ = v___y_2859_;
v___y_2826_ = v___y_2858_;
v___y_2827_ = v___y_2860_;
v___y_2828_ = v___y_2861_;
v___y_2829_ = v___x_2869_;
goto v___jp_2808_;
}
else
{
lean_object* v___x_2870_; 
v___x_2870_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2809_ = v___y_2843_;
v___y_2810_ = v___y_2844_;
v___y_2811_ = v___y_2846_;
v___y_2812_ = v___y_2845_;
v___y_2813_ = v___y_2847_;
v___y_2814_ = v___y_2848_;
v___y_2815_ = v___x_2864_;
v___y_2816_ = v___y_2849_;
v___y_2817_ = v___y_2850_;
v___y_2818_ = v___y_2851_;
v___y_2819_ = v___y_2852_;
v___y_2820_ = v___y_2853_;
v___y_2821_ = v___y_2854_;
v___y_2822_ = v___y_2855_;
v___y_2823_ = v___y_2857_;
v___y_2824_ = v___y_2856_;
v___y_2825_ = v___y_2859_;
v___y_2826_ = v___y_2858_;
v___y_2827_ = v___y_2860_;
v___y_2828_ = v___y_2861_;
v___y_2829_ = v___x_2870_;
goto v___jp_2808_;
}
}
v___jp_2871_:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
lean_inc_ref_n(v___y_2884_, 2);
v___x_2893_ = l_Array_append___redArg(v___y_2884_, v___y_2892_);
lean_dec_ref(v___y_2892_);
lean_inc_n(v___y_2891_, 2);
lean_inc_n(v___y_2872_, 2);
v___x_2894_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2894_, 0, v___y_2872_);
lean_ctor_set(v___x_2894_, 1, v___y_2891_);
lean_ctor_set(v___x_2894_, 2, v___x_2893_);
v___x_2895_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2895_, 0, v___y_2872_);
lean_ctor_set(v___x_2895_, 1, v___y_2891_);
lean_ctor_set(v___x_2895_, 2, v___y_2884_);
lean_inc(v___y_2885_);
v___x_2896_ = l_Lean_Syntax_node5(v___y_2872_, v___y_2879_, v___y_2887_, v___y_2885_, v___y_2877_, v___x_2894_, v___x_2895_);
v___y_2676_ = v___y_2885_;
v___y_2677_ = v___y_2875_;
v___y_2678_ = v___y_2889_;
v___y_2679_ = v___y_2876_;
v___y_2680_ = v___y_2888_;
v___y_2681_ = v___y_2881_;
v_stxForExecution_2682_ = v___x_2896_;
v___y_2683_ = v___y_2886_;
v___y_2684_ = v___y_2882_;
v___y_2685_ = v___y_2878_;
v___y_2686_ = v___y_2883_;
v___y_2687_ = v___y_2880_;
v___y_2688_ = v___y_2890_;
v___y_2689_ = v___y_2874_;
v___y_2690_ = v___y_2873_;
goto v___jp_2675_;
}
v___jp_2897_:
{
lean_object* v___x_2918_; lean_object* v___x_2919_; 
lean_inc_ref(v___y_2910_);
v___x_2918_ = l_Array_append___redArg(v___y_2910_, v___y_2917_);
lean_dec_ref(v___y_2917_);
lean_inc(v___y_2916_);
lean_inc(v___y_2898_);
v___x_2919_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2919_, 0, v___y_2898_);
lean_ctor_set(v___x_2919_, 1, v___y_2916_);
lean_ctor_set(v___x_2919_, 2, v___x_2918_);
if (lean_obj_tag(v___y_2913_) == 1)
{
lean_object* v_val_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v_val_2920_ = lean_ctor_get(v___y_2913_, 0);
v___x_2921_ = l_Lean_SourceInfo_fromRef(v_val_2920_, v___x_2340_);
v___x_2922_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2923_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2921_);
lean_ctor_set(v___x_2923_, 1, v___x_2922_);
v___x_2924_ = l_Array_mkArray1___redArg(v___x_2923_);
v___y_2872_ = v___y_2898_;
v___y_2873_ = v___y_2899_;
v___y_2874_ = v___y_2900_;
v___y_2875_ = v___y_2901_;
v___y_2876_ = v___y_2902_;
v___y_2877_ = v___x_2919_;
v___y_2878_ = v___y_2903_;
v___y_2879_ = v___y_2904_;
v___y_2880_ = v___y_2905_;
v___y_2881_ = v___y_2906_;
v___y_2882_ = v___y_2907_;
v___y_2883_ = v___y_2908_;
v___y_2884_ = v___y_2910_;
v___y_2885_ = v___y_2909_;
v___y_2886_ = v___y_2911_;
v___y_2887_ = v___y_2912_;
v___y_2888_ = v___y_2914_;
v___y_2889_ = v___y_2913_;
v___y_2890_ = v___y_2915_;
v___y_2891_ = v___y_2916_;
v___y_2892_ = v___x_2924_;
goto v___jp_2871_;
}
else
{
lean_object* v___x_2925_; 
v___x_2925_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2872_ = v___y_2898_;
v___y_2873_ = v___y_2899_;
v___y_2874_ = v___y_2900_;
v___y_2875_ = v___y_2901_;
v___y_2876_ = v___y_2902_;
v___y_2877_ = v___x_2919_;
v___y_2878_ = v___y_2903_;
v___y_2879_ = v___y_2904_;
v___y_2880_ = v___y_2905_;
v___y_2881_ = v___y_2906_;
v___y_2882_ = v___y_2907_;
v___y_2883_ = v___y_2908_;
v___y_2884_ = v___y_2910_;
v___y_2885_ = v___y_2909_;
v___y_2886_ = v___y_2911_;
v___y_2887_ = v___y_2912_;
v___y_2888_ = v___y_2914_;
v___y_2889_ = v___y_2913_;
v___y_2890_ = v___y_2915_;
v___y_2891_ = v___y_2916_;
v___y_2892_ = v___x_2925_;
goto v___jp_2871_;
}
}
v___jp_2926_:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
lean_inc_ref_n(v___y_2945_, 2);
v___x_2948_ = l_Array_append___redArg(v___y_2945_, v___y_2947_);
lean_dec_ref(v___y_2947_);
lean_inc_n(v___y_2928_, 2);
lean_inc_n(v___y_2946_, 2);
v___x_2949_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2949_, 0, v___y_2946_);
lean_ctor_set(v___x_2949_, 1, v___y_2928_);
lean_ctor_set(v___x_2949_, 2, v___x_2948_);
v___x_2950_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2950_, 0, v___y_2946_);
lean_ctor_set(v___x_2950_, 1, v___y_2928_);
lean_ctor_set(v___x_2950_, 2, v___y_2945_);
lean_inc(v___y_2940_);
v___x_2951_ = l_Lean_Syntax_node5(v___y_2946_, v___y_2930_, v___y_2934_, v___y_2940_, v___y_2935_, v___x_2949_, v___x_2950_);
v___y_2676_ = v___y_2940_;
v___y_2677_ = v___y_2931_;
v___y_2678_ = v___y_2943_;
v___y_2679_ = v___y_2932_;
v___y_2680_ = v___y_2942_;
v___y_2681_ = v___y_2937_;
v_stxForExecution_2682_ = v___x_2951_;
v___y_2683_ = v___y_2941_;
v___y_2684_ = v___y_2938_;
v___y_2685_ = v___y_2933_;
v___y_2686_ = v___y_2939_;
v___y_2687_ = v___y_2936_;
v___y_2688_ = v___y_2944_;
v___y_2689_ = v___y_2929_;
v___y_2690_ = v___y_2927_;
goto v___jp_2675_;
}
v___jp_2952_:
{
lean_object* v___x_2973_; lean_object* v___x_2974_; 
lean_inc_ref(v___y_2970_);
v___x_2973_ = l_Array_append___redArg(v___y_2970_, v___y_2972_);
lean_dec_ref(v___y_2972_);
lean_inc(v___y_2953_);
lean_inc(v___y_2971_);
v___x_2974_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2974_, 0, v___y_2971_);
lean_ctor_set(v___x_2974_, 1, v___y_2953_);
lean_ctor_set(v___x_2974_, 2, v___x_2973_);
if (lean_obj_tag(v___y_2967_) == 1)
{
lean_object* v_val_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; 
v_val_2975_ = lean_ctor_get(v___y_2967_, 0);
v___x_2976_ = l_Lean_SourceInfo_fromRef(v_val_2975_, v___x_2340_);
v___x_2977_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_2978_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2978_, 0, v___x_2976_);
lean_ctor_set(v___x_2978_, 1, v___x_2977_);
v___x_2979_ = l_Array_mkArray1___redArg(v___x_2978_);
v___y_2927_ = v___y_2954_;
v___y_2928_ = v___y_2953_;
v___y_2929_ = v___y_2955_;
v___y_2930_ = v___y_2956_;
v___y_2931_ = v___y_2957_;
v___y_2932_ = v___y_2958_;
v___y_2933_ = v___y_2959_;
v___y_2934_ = v___y_2960_;
v___y_2935_ = v___x_2974_;
v___y_2936_ = v___y_2961_;
v___y_2937_ = v___y_2963_;
v___y_2938_ = v___y_2962_;
v___y_2939_ = v___y_2964_;
v___y_2940_ = v___y_2965_;
v___y_2941_ = v___y_2966_;
v___y_2942_ = v___y_2968_;
v___y_2943_ = v___y_2967_;
v___y_2944_ = v___y_2969_;
v___y_2945_ = v___y_2970_;
v___y_2946_ = v___y_2971_;
v___y_2947_ = v___x_2979_;
goto v___jp_2926_;
}
else
{
lean_object* v___x_2980_; 
v___x_2980_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2927_ = v___y_2954_;
v___y_2928_ = v___y_2953_;
v___y_2929_ = v___y_2955_;
v___y_2930_ = v___y_2956_;
v___y_2931_ = v___y_2957_;
v___y_2932_ = v___y_2958_;
v___y_2933_ = v___y_2959_;
v___y_2934_ = v___y_2960_;
v___y_2935_ = v___x_2974_;
v___y_2936_ = v___y_2961_;
v___y_2937_ = v___y_2963_;
v___y_2938_ = v___y_2962_;
v___y_2939_ = v___y_2964_;
v___y_2940_ = v___y_2965_;
v___y_2941_ = v___y_2966_;
v___y_2942_ = v___y_2968_;
v___y_2943_ = v___y_2967_;
v___y_2944_ = v___y_2969_;
v___y_2945_ = v___y_2970_;
v___y_2946_ = v___y_2971_;
v___y_2947_ = v___x_2980_;
goto v___jp_2926_;
}
}
v___jp_2981_:
{
lean_object* v___x_2996_; uint8_t v___x_2997_; 
v___x_2996_ = lean_array_get_size(v_argsArray_2987_);
v___x_2997_ = lean_nat_dec_eq(v___x_2996_, v___x_2356_);
if (v___x_2997_ == 0)
{
if (!lean_is_scalar(v___y_2984_))
{
lean_object* v_ref_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; 
v_ref_3010_ = lean_ctor_get(v___y_2994_, 2);
v___x_3011_ = l_Lean_SourceInfo_fromRef(v_ref_3010_, v___x_2997_);
v___x_3012_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3013_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3012_);
v___x_3014_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_3015_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9));
v___x_3016_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3016_, 0, v___x_3014_);
lean_ctor_set(v___x_3016_, 1, v___x_3015_);
v___x_3017_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_3018_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2983_) == 1)
{
lean_object* v_val_3019_; lean_object* v___x_3020_; 
v_val_3019_ = lean_ctor_get(v___y_2983_, 0);
lean_inc(v_val_3019_);
v___x_3020_ = l_Array_mkArray1___redArg(v_val_3019_);
v___y_2843_ = v___x_3016_;
v___y_2844_ = v___y_2995_;
v___y_2845_ = v___x_3017_;
v___y_2846_ = v___y_2994_;
v___y_2847_ = v___y_2983_;
v___y_2848_ = v_argsArray_2987_;
v___y_2849_ = v___y_2990_;
v___y_2850_ = v___y_2992_;
v___y_2851_ = v___y_2986_;
v___y_2852_ = v___y_2989_;
v___y_2853_ = v___y_2991_;
v___y_2854_ = v___y_2982_;
v___y_2855_ = v___x_3011_;
v___y_2856_ = v___y_2988_;
v___y_2857_ = v___x_3013_;
v___y_2858_ = v___y_2985_;
v___y_2859_ = v___y_2984_;
v___y_2860_ = v___x_3018_;
v___y_2861_ = v___y_2993_;
v___y_2862_ = v___x_3020_;
goto v___jp_2842_;
}
else
{
lean_object* v___x_3021_; 
v___x_3021_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2843_ = v___x_3016_;
v___y_2844_ = v___y_2995_;
v___y_2845_ = v___x_3017_;
v___y_2846_ = v___y_2994_;
v___y_2847_ = v___y_2983_;
v___y_2848_ = v_argsArray_2987_;
v___y_2849_ = v___y_2990_;
v___y_2850_ = v___y_2992_;
v___y_2851_ = v___y_2986_;
v___y_2852_ = v___y_2989_;
v___y_2853_ = v___y_2991_;
v___y_2854_ = v___y_2982_;
v___y_2855_ = v___x_3011_;
v___y_2856_ = v___y_2988_;
v___y_2857_ = v___x_3013_;
v___y_2858_ = v___y_2985_;
v___y_2859_ = v___y_2984_;
v___y_2860_ = v___x_3018_;
v___y_2861_ = v___y_2993_;
v___y_2862_ = v___x_3021_;
goto v___jp_2842_;
}
}
else
{
lean_object* v_ref_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; 
v_ref_2998_ = lean_ctor_get(v___y_2994_, 2);
v___x_2999_ = l_Lean_SourceInfo_fromRef(v_ref_2998_, v___x_2997_);
v___x_3000_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3001_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3000_);
v___x_3002_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_3003_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7));
v___x_3004_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_3002_);
lean_ctor_set(v___x_3004_, 1, v___x_3003_);
v___x_3005_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_3006_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2983_) == 1)
{
lean_object* v_val_3007_; lean_object* v___x_3008_; 
v_val_3007_ = lean_ctor_get(v___y_2983_, 0);
lean_inc(v_val_3007_);
v___x_3008_ = l_Array_mkArray1___redArg(v_val_3007_);
v___y_2780_ = v___x_2999_;
v___y_2781_ = v___y_2995_;
v___y_2782_ = v___y_2994_;
v___y_2783_ = v___y_2983_;
v___y_2784_ = v_argsArray_2987_;
v___y_2785_ = v___x_3001_;
v___y_2786_ = v___y_2990_;
v___y_2787_ = v___y_2992_;
v___y_2788_ = v___x_3005_;
v___y_2789_ = v___y_2986_;
v___y_2790_ = v___y_2989_;
v___y_2791_ = v___y_2991_;
v___y_2792_ = v___y_2982_;
v___y_2793_ = v___y_2988_;
v___y_2794_ = v___x_3004_;
v___y_2795_ = v___y_2985_;
v___y_2796_ = v___y_2984_;
v___y_2797_ = v___x_3006_;
v___y_2798_ = v___y_2993_;
v___y_2799_ = v___x_3008_;
goto v___jp_2779_;
}
else
{
lean_object* v___x_3009_; 
v___x_3009_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2780_ = v___x_2999_;
v___y_2781_ = v___y_2995_;
v___y_2782_ = v___y_2994_;
v___y_2783_ = v___y_2983_;
v___y_2784_ = v_argsArray_2987_;
v___y_2785_ = v___x_3001_;
v___y_2786_ = v___y_2990_;
v___y_2787_ = v___y_2992_;
v___y_2788_ = v___x_3005_;
v___y_2789_ = v___y_2986_;
v___y_2790_ = v___y_2989_;
v___y_2791_ = v___y_2991_;
v___y_2792_ = v___y_2982_;
v___y_2793_ = v___y_2988_;
v___y_2794_ = v___x_3004_;
v___y_2795_ = v___y_2985_;
v___y_2796_ = v___y_2984_;
v___y_2797_ = v___x_3006_;
v___y_2798_ = v___y_2993_;
v___y_2799_ = v___x_3009_;
goto v___jp_2779_;
}
}
}
else
{
if (!lean_is_scalar(v___y_2984_))
{
lean_object* v_ref_3035_; uint8_t v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; 
v_ref_3035_ = lean_ctor_get(v___y_2994_, 2);
v___x_3036_ = 0;
v___x_3037_ = l_Lean_SourceInfo_fromRef(v_ref_3035_, v___x_3036_);
v___x_3038_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__8));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3039_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3038_);
v___x_3040_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_3041_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__9));
v___x_3042_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3040_);
lean_ctor_set(v___x_3042_, 1, v___x_3041_);
v___x_3043_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_3044_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2983_) == 1)
{
lean_object* v_val_3045_; lean_object* v___x_3046_; 
v_val_3045_ = lean_ctor_get(v___y_2983_, 0);
lean_inc(v_val_3045_);
v___x_3046_ = l_Array_mkArray1___redArg(v_val_3045_);
v___y_2953_ = v___x_3043_;
v___y_2954_ = v___y_2995_;
v___y_2955_ = v___y_2994_;
v___y_2956_ = v___x_3039_;
v___y_2957_ = v___y_2983_;
v___y_2958_ = v_argsArray_2987_;
v___y_2959_ = v___y_2990_;
v___y_2960_ = v___x_3042_;
v___y_2961_ = v___y_2992_;
v___y_2962_ = v___y_2989_;
v___y_2963_ = v___y_2986_;
v___y_2964_ = v___y_2991_;
v___y_2965_ = v___y_2982_;
v___y_2966_ = v___y_2988_;
v___y_2967_ = v___y_2985_;
v___y_2968_ = v___y_2984_;
v___y_2969_ = v___y_2993_;
v___y_2970_ = v___x_3044_;
v___y_2971_ = v___x_3037_;
v___y_2972_ = v___x_3046_;
goto v___jp_2952_;
}
else
{
lean_object* v___x_3047_; 
v___x_3047_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2953_ = v___x_3043_;
v___y_2954_ = v___y_2995_;
v___y_2955_ = v___y_2994_;
v___y_2956_ = v___x_3039_;
v___y_2957_ = v___y_2983_;
v___y_2958_ = v_argsArray_2987_;
v___y_2959_ = v___y_2990_;
v___y_2960_ = v___x_3042_;
v___y_2961_ = v___y_2992_;
v___y_2962_ = v___y_2989_;
v___y_2963_ = v___y_2986_;
v___y_2964_ = v___y_2991_;
v___y_2965_ = v___y_2982_;
v___y_2966_ = v___y_2988_;
v___y_2967_ = v___y_2985_;
v___y_2968_ = v___y_2984_;
v___y_2969_ = v___y_2993_;
v___y_2970_ = v___x_3044_;
v___y_2971_ = v___x_3037_;
v___y_2972_ = v___x_3047_;
goto v___jp_2952_;
}
}
else
{
lean_object* v_ref_3022_; uint8_t v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; 
v_ref_3022_ = lean_ctor_get(v___y_2994_, 2);
v___x_3023_ = 0;
v___x_3024_ = l_Lean_SourceInfo_fromRef(v_ref_3022_, v___x_3023_);
v___x_3025_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__6));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3026_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3025_);
v___x_3027_ = l_Lean_SourceInfo_fromRef(v_tk_2357_, v___x_2340_);
v___x_3028_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__7));
v___x_3029_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3029_, 0, v___x_3027_);
lean_ctor_set(v___x_3029_, 1, v___x_3028_);
v___x_3030_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_3031_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
if (lean_obj_tag(v___y_2983_) == 1)
{
lean_object* v_val_3032_; lean_object* v___x_3033_; 
v_val_3032_ = lean_ctor_get(v___y_2983_, 0);
lean_inc(v_val_3032_);
v___x_3033_ = l_Array_mkArray1___redArg(v_val_3032_);
v___y_2898_ = v___x_3024_;
v___y_2899_ = v___y_2995_;
v___y_2900_ = v___y_2994_;
v___y_2901_ = v___y_2983_;
v___y_2902_ = v_argsArray_2987_;
v___y_2903_ = v___y_2990_;
v___y_2904_ = v___x_3026_;
v___y_2905_ = v___y_2992_;
v___y_2906_ = v___y_2986_;
v___y_2907_ = v___y_2989_;
v___y_2908_ = v___y_2991_;
v___y_2909_ = v___y_2982_;
v___y_2910_ = v___x_3031_;
v___y_2911_ = v___y_2988_;
v___y_2912_ = v___x_3029_;
v___y_2913_ = v___y_2985_;
v___y_2914_ = v___y_2984_;
v___y_2915_ = v___y_2993_;
v___y_2916_ = v___x_3030_;
v___y_2917_ = v___x_3033_;
goto v___jp_2897_;
}
else
{
lean_object* v___x_3034_; 
v___x_3034_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_2898_ = v___x_3024_;
v___y_2899_ = v___y_2995_;
v___y_2900_ = v___y_2994_;
v___y_2901_ = v___y_2983_;
v___y_2902_ = v_argsArray_2987_;
v___y_2903_ = v___y_2990_;
v___y_2904_ = v___x_3026_;
v___y_2905_ = v___y_2992_;
v___y_2906_ = v___y_2986_;
v___y_2907_ = v___y_2989_;
v___y_2908_ = v___y_2991_;
v___y_2909_ = v___y_2982_;
v___y_2910_ = v___x_3031_;
v___y_2911_ = v___y_2988_;
v___y_2912_ = v___x_3029_;
v___y_2913_ = v___y_2985_;
v___y_2914_ = v___y_2984_;
v___y_2915_ = v___y_2993_;
v___y_2916_ = v___x_3030_;
v___y_2917_ = v___x_3034_;
goto v___jp_2897_;
}
}
}
}
v___jp_3048_:
{
lean_object* v___y_3064_; uint8_t v___y_3065_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_3055_, v___y_3053_, v___y_3049_, v___y_3061_, v___y_3058_);
v___y_3064_ = _res.v0;
v___y_3065_ = _res.v1;
}
if (v___y_3065_ == 0)
{
lean_object* v___y_3066_; uint8_t v___y_3067_; 
{
struct lean_results_1 _res = l_Lean_LibrarySuggestions_select(v___y_3064_, v___y_3063_, v___y_3053_, v___y_3049_, v___y_3061_, v___y_3058_);
v___y_3066_ = _res.v0;
v___y_3067_ = _res.v1;
}
if (v___y_3067_ == 0)
{
size_t v_sz_3068_; size_t v___x_3069_; lean_object* v___y_3070_; uint8_t v___y_3071_; 
v_sz_3068_ = lean_array_size(v___y_3066_);
v___x_3069_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__1(v___y_3066_, v_sz_3068_, v___x_3069_, v___y_3062_, v___y_3050_, v___y_3055_, v___y_3052_, v___y_3056_, v___y_3053_, v___y_3049_, v___y_3061_, v___y_3058_);
v___y_3070_ = _res.v0;
v___y_3071_ = _res.v1;
}
lean_dec(v___y_3066_);
if (v___y_3071_ == 0)
{
v___y_2982_ = v___y_3057_;
v___y_2983_ = v___y_3051_;
v___y_2984_ = v___y_3060_;
v___y_2985_ = v___y_3059_;
v___y_2986_ = v___y_3054_;
v_argsArray_2987_ = v___y_3070_;
v___y_2988_ = v___y_3050_;
v___y_2989_ = v___y_3055_;
v___y_2990_ = v___y_3052_;
v___y_2991_ = v___y_3056_;
v___y_2992_ = v___y_3053_;
v___y_2993_ = v___y_3049_;
v___y_2994_ = v___y_3061_;
v___y_2995_ = v___y_3058_;
goto v___jp_2981_;
}
else
{
uint8_t v_tag_3072_; 
lean_dec(v___y_3060_);
lean_dec(v___y_3059_);
lean_dec(v___y_3057_);
lean_dec(v___y_3051_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
v_tag_3072_ = 1;
struct lean_results_1 _res = {v___y_3070_, v_tag_3072_};
return _res;
}
}
else
{
uint8_t v_tag_3073_; 
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3060_);
lean_dec(v___y_3059_);
lean_dec(v___y_3057_);
lean_dec(v___y_3051_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
v_tag_3073_ = 1;
struct lean_results_1 _res = {v___y_3066_, v_tag_3073_};
return _res;
}
}
else
{
uint8_t v_tag_3074_; 
lean_dec_ref(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3060_);
lean_dec(v___y_3059_);
lean_dec(v___y_3057_);
lean_dec(v___y_3051_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
v_tag_3074_ = 1;
struct lean_results_1 _res = {v___y_3064_, v_tag_3074_};
return _res;
}
}
v___jp_3075_:
{
lean_object* v_config_3091_; uint8_t v_suggestions_3092_; 
v_config_3091_ = lean_ctor_get(v___y_3081_, 0);
lean_inc_ref(v_config_3091_);
lean_dec_ref(v___y_3081_);
v_suggestions_3092_ = lean_ctor_get_uint8(v_config_3091_, sizeof(void*)*3 + 26);
if (v_suggestions_3092_ == 0)
{
lean_dec_ref(v_config_3091_);
lean_dec_ref(v___f_2344_);
v___y_2982_ = v___y_3085_;
v___y_2983_ = v___y_3078_;
v___y_2984_ = v___y_3088_;
v___y_2985_ = v___y_3087_;
v___y_2986_ = v___y_3082_;
v_argsArray_2987_ = v___y_3090_;
v___y_2988_ = v___y_3077_;
v___y_2989_ = v___y_3083_;
v___y_2990_ = v___y_3079_;
v___y_2991_ = v___y_3084_;
v___y_2992_ = v___y_3080_;
v___y_2993_ = v___y_3076_;
v___y_2994_ = v___y_3089_;
v___y_2995_ = v___y_3086_;
goto v___jp_2981_;
}
else
{
lean_object* v_maxSuggestions_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
v_maxSuggestions_3093_ = lean_ctor_get(v_config_3091_, 2);
lean_inc(v_maxSuggestions_3093_);
lean_dec_ref(v_config_3091_);
v___x_3094_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__10));
v___x_3095_ = lean_box(0);
if (!lean_is_scalar(v_maxSuggestions_3093_))
{
lean_object* v_val_3098_; lean_object* v___x_3099_; 
v_val_3098_ = lean_ctor_get(v_maxSuggestions_3093_, 0);
lean_inc(v_val_3098_);
lean_dec_ref_known(v_maxSuggestions_3093_, 1);
v___x_3099_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3099_, 0, v_val_3098_);
lean_ctor_set(v___x_3099_, 1, v___x_3094_);
lean_ctor_set(v___x_3099_, 2, v___f_2344_);
lean_ctor_set(v___x_3099_, 3, v___x_3095_);
v___y_3049_ = v___y_3076_;
v___y_3050_ = v___y_3077_;
v___y_3051_ = v___y_3078_;
v___y_3052_ = v___y_3079_;
v___y_3053_ = v___y_3080_;
v___y_3054_ = v___y_3082_;
v___y_3055_ = v___y_3083_;
v___y_3056_ = v___y_3084_;
v___y_3057_ = v___y_3085_;
v___y_3058_ = v___y_3086_;
v___y_3059_ = v___y_3087_;
v___y_3060_ = v___y_3088_;
v___y_3061_ = v___y_3089_;
v___y_3062_ = v___y_3090_;
v___y_3063_ = v___x_3099_;
goto v___jp_3048_;
}
else
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3096_ = lean_unsigned_to_nat(100u);
v___x_3097_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v___x_3094_);
lean_ctor_set(v___x_3097_, 2, v___f_2344_);
lean_ctor_set(v___x_3097_, 3, v___x_3095_);
v___y_3049_ = v___y_3076_;
v___y_3050_ = v___y_3077_;
v___y_3051_ = v___y_3078_;
v___y_3052_ = v___y_3079_;
v___y_3053_ = v___y_3080_;
v___y_3054_ = v___y_3082_;
v___y_3055_ = v___y_3083_;
v___y_3056_ = v___y_3084_;
v___y_3057_ = v___y_3085_;
v___y_3058_ = v___y_3086_;
v___y_3059_ = v___y_3087_;
v___y_3060_ = v___y_3088_;
v___y_3061_ = v___y_3089_;
v___y_3062_ = v___y_3090_;
v___y_3063_ = v___x_3097_;
goto v___jp_3048_;
}
}
}
v___jp_3100_:
{
uint8_t v___x_3114_; lean_object* v___y_3115_; uint8_t v___y_3116_; 
v___x_3114_ = 1;
lean_inc(v___y_3107_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabSimpConfig___redArg(v___y_3107_, v___x_3114_, v___y_3102_, v___y_3112_, v___y_3109_);
v___y_3115_ = _res.v0;
v___y_3116_ = _res.v1;
}
if (v___y_3116_ == 0)
{
if (lean_obj_tag(v___y_3108_) == 1)
{
lean_object* v_val_3117_; lean_object* v___x_3118_; 
v_val_3117_ = lean_ctor_get(v___y_3108_, 0);
lean_inc(v_val_3117_);
lean_dec_ref_known(v___y_3108_, 1);
v___x_3118_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_val_3117_);
lean_dec(v_val_3117_);
v___y_3076_ = v___y_3101_;
v___y_3077_ = v___y_3102_;
v___y_3078_ = v___y_3113_;
v___y_3079_ = v___y_3103_;
v___y_3080_ = v___y_3104_;
v___y_3081_ = v___y_3115_;
v___y_3082_ = v___x_3114_;
v___y_3083_ = v___y_3105_;
v___y_3084_ = v___y_3106_;
v___y_3085_ = v___y_3107_;
v___y_3086_ = v___y_3109_;
v___y_3087_ = v___y_3111_;
v___y_3088_ = v___y_3110_;
v___y_3089_ = v___y_3112_;
v___y_3090_ = v___x_3118_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3119_; 
lean_dec(v___y_3108_);
v___x_3119_ = ((lean_object*)(l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0));
v___y_3076_ = v___y_3101_;
v___y_3077_ = v___y_3102_;
v___y_3078_ = v___y_3113_;
v___y_3079_ = v___y_3103_;
v___y_3080_ = v___y_3104_;
v___y_3081_ = v___y_3115_;
v___y_3082_ = v___x_3114_;
v___y_3083_ = v___y_3105_;
v___y_3084_ = v___y_3106_;
v___y_3085_ = v___y_3107_;
v___y_3086_ = v___y_3109_;
v___y_3087_ = v___y_3111_;
v___y_3088_ = v___y_3110_;
v___y_3089_ = v___y_3112_;
v___y_3090_ = v___x_3119_;
goto v___jp_3075_;
}
}
else
{
uint8_t v_tag_3120_; 
lean_dec(v___y_3113_);
lean_dec(v___y_3111_);
lean_dec(v___y_3110_);
lean_dec(v___y_3108_);
lean_dec(v___y_3107_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
v_tag_3120_ = 1;
struct lean_results_1 _res = {v___y_3115_, v_tag_3120_};
return _res;
}
}
v___jp_3121_:
{
lean_object* v___x_3135_; 
v___x_3135_ = l_Lean_Syntax_getOptional_x3f(v___y_3123_);
lean_dec(v___y_3123_);
if (!lean_is_scalar(v___x_3135_))
{
lean_object* v_val_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3144_; 
v_val_3137_ = lean_ctor_get(v___x_3135_, 0);
v_isSharedCheck_3144_ = !lean_is_exclusive(v___x_3135_);
if (v_isSharedCheck_3144_ == 0)
{
v___x_3139_ = v___x_3135_;
v_isShared_3140_ = v_isSharedCheck_3144_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_val_3137_);
lean_dec(v___x_3135_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3144_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___x_3142_; 
if (v_isShared_3140_ == 0)
{
v___x_3142_ = v___x_3139_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_val_3137_);
v___x_3142_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
v___y_3101_ = v___y_3132_;
v___y_3102_ = v___y_3127_;
v___y_3103_ = v___y_3129_;
v___y_3104_ = v___y_3131_;
v___y_3105_ = v___y_3128_;
v___y_3106_ = v___y_3130_;
v___y_3107_ = v___y_3122_;
v___y_3108_ = v_args_3126_;
v___y_3109_ = v___y_3134_;
v___y_3110_ = v___y_3125_;
v___y_3111_ = v___y_3124_;
v___y_3112_ = v___y_3133_;
v___y_3113_ = v___x_3142_;
goto v___jp_3100_;
}
}
}
else
{
lean_object* v___x_3136_; 
v___x_3136_ = lean_box(0);
v___y_3101_ = v___y_3132_;
v___y_3102_ = v___y_3127_;
v___y_3103_ = v___y_3129_;
v___y_3104_ = v___y_3131_;
v___y_3105_ = v___y_3128_;
v___y_3106_ = v___y_3130_;
v___y_3107_ = v___y_3122_;
v___y_3108_ = v_args_3126_;
v___y_3109_ = v___y_3134_;
v___y_3110_ = v___y_3125_;
v___y_3111_ = v___y_3124_;
v___y_3112_ = v___y_3133_;
v___y_3113_ = v___x_3136_;
goto v___jp_3100_;
}
}
v___jp_3146_:
{
lean_object* v___x_3160_; lean_object* v___x_3161_; uint8_t v___x_3162_; 
v___x_3160_ = lean_unsigned_to_nat(3u);
v___x_3161_ = l_Lean_Syntax_getArg(v___y_3147_, v___x_3160_);
lean_dec(v___y_3147_);
v___x_3162_ = l_Lean_Syntax_isNone(v___x_3161_);
if (v___x_3162_ == 0)
{
uint8_t v___x_3163_; 
lean_inc(v___x_3161_);
v___x_3163_ = l_Lean_Syntax_matchesNull(v___x_3161_, v___x_3145_);
if (v___x_3163_ == 0)
{
lean_dec(v___x_3161_);
lean_dec(v_o_3151_);
lean_dec(v___y_3150_);
lean_dec(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3166_ = l_Lean_Syntax_getArg(v___x_3161_, v___x_2356_);
lean_dec(v___x_3161_);
v___x_3167_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__11));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3168_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3167_);
lean_inc(v___x_3166_);
v___x_3169_ = l_Lean_Syntax_isOfKind(v___x_3166_, v___x_3168_);
lean_dec(v___x_3168_);
if (v___x_3169_ == 0)
{
lean_dec(v___x_3166_);
lean_dec(v_o_3151_);
lean_dec(v___y_3150_);
lean_dec(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3172_; lean_object* v_args_3173_; lean_object* v___x_3174_; 
v___x_3172_ = l_Lean_Syntax_getArg(v___x_3166_, v___x_3145_);
lean_dec(v___x_3166_);
v_args_3173_ = l_Lean_Syntax_getArgs(v___x_3172_);
lean_dec(v___x_3172_);
v___x_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3174_, 0, v_args_3173_);
v___y_3122_ = v___y_3148_;
v___y_3123_ = v___y_3149_;
v___y_3124_ = v_o_3151_;
v___y_3125_ = v___y_3150_;
v_args_3126_ = v___x_3174_;
v___y_3127_ = v___y_3152_;
v___y_3128_ = v___y_3153_;
v___y_3129_ = v___y_3154_;
v___y_3130_ = v___y_3155_;
v___y_3131_ = v___y_3156_;
v___y_3132_ = v___y_3157_;
v___y_3133_ = v___y_3158_;
v___y_3134_ = v___y_3159_;
goto v___jp_3121_;
}
}
}
else
{
lean_object* v___x_3175_; 
lean_dec(v___x_3161_);
v___x_3175_ = lean_box(0);
v___y_3122_ = v___y_3148_;
v___y_3123_ = v___y_3149_;
v___y_3124_ = v_o_3151_;
v___y_3125_ = v___y_3150_;
v_args_3126_ = v___x_3175_;
v___y_3127_ = v___y_3152_;
v___y_3128_ = v___y_3153_;
v___y_3129_ = v___y_3154_;
v___y_3130_ = v___y_3155_;
v___y_3131_ = v___y_3156_;
v___y_3132_ = v___y_3157_;
v___y_3133_ = v___y_3158_;
v___y_3134_ = v___y_3159_;
goto v___jp_3121_;
}
}
v___jp_3176_:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; uint8_t v___x_3190_; 
v___x_3186_ = lean_unsigned_to_nat(2u);
v___x_3187_ = l_Lean_Syntax_getArg(v_stx_2339_, v___x_3186_);
v___x_3188_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__12));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3189_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3188_);
lean_inc(v___x_3187_);
v___x_3190_ = l_Lean_Syntax_isOfKind(v___x_3187_, v___x_3189_);
lean_dec(v___x_3189_);
if (v___x_3190_ == 0)
{
lean_dec(v___x_3187_);
lean_dec(v_bang_3177_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_cfg_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; uint8_t v___x_3196_; 
v_cfg_3193_ = l_Lean_Syntax_getArg(v___x_3187_, v___x_2356_);
v___x_3194_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__15));
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___x_2342_);
lean_inc_ref(v___x_2341_);
v___x_3195_ = l_Lean_Name_mkStr4(v___x_2341_, v___x_2342_, v___x_2343_, v___x_3194_);
lean_inc(v_cfg_3193_);
v___x_3196_ = l_Lean_Syntax_isOfKind(v_cfg_3193_, v___x_3195_);
lean_dec(v___x_3195_);
if (v___x_3196_ == 0)
{
lean_dec(v_cfg_3193_);
lean_dec(v___x_3187_);
lean_dec(v_bang_3177_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3199_; lean_object* v___x_3200_; uint8_t v___x_3201_; 
v___x_3199_ = l_Lean_Syntax_getArg(v___x_3187_, v___x_3145_);
v___x_3200_ = l_Lean_Syntax_getArg(v___x_3187_, v___x_3186_);
v___x_3201_ = l_Lean_Syntax_isNone(v___x_3200_);
if (v___x_3201_ == 0)
{
uint8_t v___x_3202_; 
lean_inc(v___x_3200_);
v___x_3202_ = l_Lean_Syntax_matchesNull(v___x_3200_, v___x_3145_);
if (v___x_3202_ == 0)
{
lean_dec(v___x_3200_);
lean_dec(v___x_3199_);
lean_dec(v_cfg_3193_);
lean_dec(v___x_3187_);
lean_dec(v_bang_3177_);
lean_dec(v_tk_2357_);
lean_dec_ref(v___f_2344_);
lean_dec_ref(v___x_2343_);
lean_dec_ref(v___x_2342_);
lean_dec_ref(v___x_2341_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_o_3205_; lean_object* v___x_3206_; 
v_o_3205_ = l_Lean_Syntax_getArg(v___x_3200_, v___x_2356_);
lean_dec(v___x_3200_);
v___x_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3206_, 0, v_o_3205_);
v___y_3147_ = v___x_3187_;
v___y_3148_ = v_cfg_3193_;
v___y_3149_ = v___x_3199_;
v___y_3150_ = v_bang_3177_;
v_o_3151_ = v___x_3206_;
v___y_3152_ = v___y_3178_;
v___y_3153_ = v___y_3179_;
v___y_3154_ = v___y_3180_;
v___y_3155_ = v___y_3181_;
v___y_3156_ = v___y_3182_;
v___y_3157_ = v___y_3183_;
v___y_3158_ = v___y_3184_;
v___y_3159_ = v___y_3185_;
goto v___jp_3146_;
}
}
else
{
lean_object* v___x_3207_; 
lean_dec(v___x_3200_);
v___x_3207_ = lean_box(0);
v___y_3147_ = v___x_3187_;
v___y_3148_ = v_cfg_3193_;
v___y_3149_ = v___x_3199_;
v___y_3150_ = v_bang_3177_;
v_o_3151_ = v___x_3207_;
v___y_3152_ = v___y_3178_;
v___y_3153_ = v___y_3179_;
v___y_3154_ = v___y_3180_;
v___y_3155_ = v___y_3181_;
v___y_3156_ = v___y_3182_;
v___y_3157_ = v___y_3183_;
v___y_3158_ = v___y_3184_;
v___y_3159_ = v___y_3185_;
goto v___jp_3146_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___boxed(lean_object* v___x_3216_, lean_object* v_stx_3217_, lean_object* v___x_3218_, lean_object* v___x_3219_, lean_object* v___x_3220_, lean_object* v___x_3221_, lean_object* v___f_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_){
_start:
{
uint8_t v___x_25440__boxed_3232_; uint8_t v___x_25441__boxed_3233_; lean_object* v_res_3234_; 
v___x_25440__boxed_3232_ = lean_unbox(v___x_3216_);
v___x_25441__boxed_3233_ = lean_unbox(v___x_3218_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1(v___x_25440__boxed_3232_, v_stx_3217_, v___x_25441__boxed_3233_, v___x_3219_, v___x_3220_, v___x_3221_, v___f_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_);
v_res_3234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3234_, 0, _res.v0);
}
lean_dec(v___y_3230_);
lean_dec_ref(v___y_3229_);
lean_dec(v___y_3228_);
lean_dec_ref(v___y_3227_);
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec(v_stx_3217_);
return v_res_3234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalSimpAllTrace(lean_object* v_stx_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_){
_start:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; uint8_t v___x_3255_; uint8_t v___x_3256_; lean_object* v___f_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___y_3260_; lean_object* v___x_3261_; 
v___x_3251_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0));
v___x_3252_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1));
v___x_3253_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2));
v___x_3254_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1));
lean_inc(v_stx_3241_);
v___x_3255_ = l_Lean_Syntax_isOfKind(v_stx_3241_, v___x_3254_);
v___x_3256_ = 1;
v___f_3257_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___closed__2));
v___x_3258_ = lean_box(v___x_3255_);
v___x_3259_ = lean_box(v___x_3256_);
v___y_3260_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___boxed), 16, 7);
lean_closure_set(v___y_3260_, 0, v___x_3258_);
lean_closure_set(v___y_3260_, 1, v_stx_3241_);
lean_closure_set(v___y_3260_, 2, v___x_3259_);
lean_closure_set(v___y_3260_, 3, v___x_3251_);
lean_closure_set(v___y_3260_, 4, v___x_3252_);
lean_closure_set(v___y_3260_, 5, v___x_3253_);
lean_closure_set(v___y_3260_, 6, v___f_3257_);
v___x_3261_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withSimpDiagnostics___boxed), 10, 1);
lean_closure_set(v___x_3261_, 0, v___y_3260_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___x_3261_, v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_, v_a_3249_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalSimpAllTrace___boxed(lean_object* v_stx_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_){
_start:
{
lean_object* v_res_3274_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalSimpAllTrace(v_stx_3264_, v_a_3265_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_);
v_res_3274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3274_, 0, _res.v0);
}
lean_dec(v_a_3272_);
lean_dec_ref(v_a_3271_);
lean_dec(v_a_3270_);
lean_dec_ref(v_a_3269_);
lean_dec(v_a_3268_);
lean_dec_ref(v_a_3267_);
lean_dec(v_a_3266_);
lean_dec_ref(v_a_3265_);
return v_res_3274_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0(lean_object* v___x_3275_, lean_object* v_as_3276_, lean_object* v_as_x27_3277_, lean_object* v_b_3278_, lean_object* v_a_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___redArg(v___x_3275_, v_as_x27_3277_, v_b_3278_, v___y_3286_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0___boxed(lean_object* v___x_3291_, lean_object* v_as_3292_, lean_object* v_as_x27_3293_, lean_object* v_b_3294_, lean_object* v_a_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_){
_start:
{
lean_object* v_res_3305_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpAllTrace_spec__0(v___x_3291_, v_as_3292_, v_as_x27_3293_, v_b_3294_, v_a_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_);
v_res_3305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3305_, 0, _res.v0);
}
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec(v___y_3301_);
lean_dec_ref(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v_as_x27_3293_);
lean_dec(v_as_3292_);
lean_dec(v___x_3291_);
return v_res_3305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1(){
_start:
{
lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3313_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_3314_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___closed__1));
v___x_3315_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1));
v___x_3316_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalSimpAllTrace___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3313_, v___x_3314_, v___x_3315_, v___x_3316_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___boxed(lean_object* v_a_3319_){
_start:
{
lean_object* v_res_3320_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1();
v_res_3320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3320_, 0, _res.v0);
}
return v_res_3320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3(){
_start:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3346_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___closed__1));
v___x_3347_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3346_, v___x_3347_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___boxed(lean_object* v_a_3350_){
_start:
{
lean_object* v_res_3351_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3();
v_res_3351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3351_, 0, _res.v0);
}
return v_res_3351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg(lean_object* v_ctx_3352_, lean_object* v_simprocs_3353_, lean_object* v_fvarIdsToSimp_3354_, uint8_t v_simplifyTarget_3355_, lean_object* v_a_3356_, lean_object* v_a_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_){
_start:
{
lean_object* v___y_3362_; uint8_t v___y_3363_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___y_3367_; uint8_t v___y_3368_; 
v___x_3364_ = lean_unsigned_to_nat(32u);
v___x_3365_ = lean_mk_empty_array_with_capacity(v___x_3364_);
lean_dec_ref(v___x_3365_);
v___x_3366_ = lean_obj_once(&l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5, &l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5_once, _init_l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_dsimpGoal(v___y_3362_, v_ctx_3352_, v_simprocs_3353_, v_simplifyTarget_3355_, v_fvarIdsToSimp_3354_, v___x_3366_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_);
v___y_3367_ = _res.v0;
v___y_3368_ = _res.v1;
}
if (v___y_3368_ == 0)
{
lean_object* v_fst_3369_; 
v_fst_3369_ = lean_ctor_get(v___y_3367_, 0);
if (!lean_is_scalar(v_fst_3369_))
{
lean_object* v_snd_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3389_; 
lean_inc_ref(v_fst_3369_);
v_snd_3376_ = lean_ctor_get(v___y_3367_, 1);
v_isSharedCheck_3389_ = !lean_is_exclusive(v___y_3367_);
if (v_isSharedCheck_3389_ == 0)
{
lean_object* v_unused_3390_; 
v_unused_3390_ = lean_ctor_get(v___y_3367_, 0);
lean_dec(v_unused_3390_);
v___x_3378_ = v___y_3367_;
v_isShared_3379_ = v_isSharedCheck_3389_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_snd_3376_);
lean_dec(v___y_3367_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3389_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v_val_3380_; lean_object* v___x_3381_; lean_object* v___x_3383_; 
v_val_3380_ = lean_ctor_get(v_fst_3369_, 0);
lean_inc(v_val_3380_);
lean_dec_ref_known(v_fst_3369_, 1);
v___x_3381_ = lean_box(0);
if (v_isShared_3379_ == 0)
{
lean_ctor_set_tag(v___x_3378_, 1);
lean_ctor_set(v___x_3378_, 1, v___x_3381_);
lean_ctor_set(v___x_3378_, 0, v_val_3380_);
v___x_3383_ = v___x_3378_;
goto v_reusejp_3382_;
}
else
{
lean_object* v_reuseFailAlloc_3388_; 
v_reuseFailAlloc_3388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3388_, 0, v_val_3380_);
lean_ctor_set(v_reuseFailAlloc_3388_, 1, v___x_3381_);
v___x_3383_ = v_reuseFailAlloc_3388_;
goto v_reusejp_3382_;
}
v_reusejp_3382_:
{
lean_object* v___y_3384_; uint8_t v___y_3385_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_3383_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_);
v___y_3384_ = _res.v0;
v___y_3385_ = _res.v1;
}
if (v___y_3385_ == 0)
{
uint8_t v_tag_3386_; 
lean_dec(v___y_3384_);
v_tag_3386_ = 0;
struct lean_results_1 _res = {v_snd_3376_, v_tag_3386_};
return _res;
}
else
{
uint8_t v_tag_3387_; 
lean_dec(v_snd_3376_);
v_tag_3387_ = 1;
struct lean_results_1 _res = {v___y_3384_, v_tag_3387_};
return _res;
}
}
}
}
else
{
lean_object* v_snd_3370_; lean_object* v___x_3371_; lean_object* v___y_3372_; uint8_t v___y_3373_; 
v_snd_3370_ = lean_ctor_get(v___y_3367_, 1);
lean_inc(v_snd_3370_);
lean_dec(v___y_3367_);
v___x_3371_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_3371_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_);
v___y_3372_ = _res.v0;
v___y_3373_ = _res.v1;
}
if (v___y_3373_ == 0)
{
uint8_t v_tag_3374_; 
lean_dec(v___y_3372_);
v_tag_3374_ = 0;
struct lean_results_1 _res = {v_snd_3370_, v_tag_3374_};
return _res;
}
else
{
uint8_t v_tag_3375_; 
lean_dec(v_snd_3370_);
v_tag_3375_ = 1;
struct lean_results_1 _res = {v___y_3372_, v_tag_3375_};
return _res;
}
}
}
else
{
uint8_t v_tag_3391_; 
v_tag_3391_ = 1;
struct lean_results_1 _res = {v___y_3367_, v_tag_3391_};
return _res;
}
}
else
{
uint8_t v_tag_3392_; 
lean_dec_ref(v_fvarIdsToSimp_3354_);
lean_dec_ref(v_simprocs_3353_);
lean_dec_ref(v_ctx_3352_);
v_tag_3392_ = 1;
struct lean_results_1 _res = {v___y_3362_, v_tag_3392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg___boxed(lean_object* v_ctx_3393_, lean_object* v_simprocs_3394_, lean_object* v_fvarIdsToSimp_3395_, lean_object* v_simplifyTarget_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_){
_start:
{
uint8_t v_simplifyTarget_boxed_3403_; lean_object* v_res_3404_; 
v_simplifyTarget_boxed_3403_ = lean_unbox(v_simplifyTarget_3396_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg(v_ctx_3393_, v_simprocs_3394_, v_fvarIdsToSimp_3395_, v_simplifyTarget_boxed_3403_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_);
v_res_3404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3404_, 0, _res.v0);
}
lean_dec(v_a_3401_);
lean_dec_ref(v_a_3400_);
lean_dec(v_a_3399_);
lean_dec_ref(v_a_3398_);
lean_dec(v_a_3397_);
return v_res_3404_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go(lean_object* v_ctx_3405_, lean_object* v_simprocs_3406_, lean_object* v_fvarIdsToSimp_3407_, uint8_t v_simplifyTarget_3408_, lean_object* v_a_3409_, lean_object* v_a_3410_, lean_object* v_a_3411_, lean_object* v_a_3412_, lean_object* v_a_3413_, lean_object* v_a_3414_, lean_object* v_a_3415_, lean_object* v_a_3416_){
_start:
{
return l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg(v_ctx_3405_, v_simprocs_3406_, v_fvarIdsToSimp_3407_, v_simplifyTarget_3408_, v_a_3410_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___boxed(lean_object* v_ctx_3420_, lean_object* v_simprocs_3421_, lean_object* v_fvarIdsToSimp_3422_, lean_object* v_simplifyTarget_3423_, lean_object* v_a_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_){
_start:
{
uint8_t v_simplifyTarget_boxed_3433_; lean_object* v_res_3434_; 
v_simplifyTarget_boxed_3433_ = lean_unbox(v_simplifyTarget_3423_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go(v_ctx_3420_, v_simprocs_3421_, v_fvarIdsToSimp_3422_, v_simplifyTarget_boxed_3433_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_);
v_res_3434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3434_, 0, _res.v0);
}
lean_dec(v_a_3431_);
lean_dec_ref(v_a_3430_);
lean_dec(v_a_3429_);
lean_dec_ref(v_a_3428_);
lean_dec(v_a_3427_);
lean_dec_ref(v_a_3426_);
lean_dec(v_a_3425_);
lean_dec_ref(v_a_3424_);
return v_res_3434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_dsimpLocation_x27___lam__0(lean_object* v_ctx_3435_, lean_object* v_simprocs_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_){
_start:
{
lean_object* v___y_3446_; uint8_t v___y_3447_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_3438_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_);
v___y_3446_ = _res.v0;
v___y_3447_ = _res.v1;
}
if (v___y_3447_ == 0)
{
lean_object* v___y_3448_; uint8_t v___y_3449_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getNondepPropHyps(v___y_3446_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_);
v___y_3448_ = _res.v0;
v___y_3449_ = _res.v1;
}
if (v___y_3449_ == 0)
{
uint8_t v___x_3450_; 
v___x_3450_ = 1;
return l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg(v_ctx_3435_, v_simprocs_3436_, v___y_3448_, v___x_3450_, v___y_3438_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_);
}
else
{
uint8_t v_tag_3453_; 
lean_dec_ref(v_simprocs_3436_);
lean_dec_ref(v_ctx_3435_);
v_tag_3453_ = 1;
struct lean_results_1 _res = {v___y_3448_, v_tag_3453_};
return _res;
}
}
else
{
uint8_t v_tag_3454_; 
lean_dec_ref(v_simprocs_3436_);
lean_dec_ref(v_ctx_3435_);
v_tag_3454_ = 1;
struct lean_results_1 _res = {v___y_3446_, v_tag_3454_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_dsimpLocation_x27___lam__0___boxed(lean_object* v_ctx_3455_, lean_object* v_simprocs_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_){
_start:
{
lean_object* v_res_3466_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_dsimpLocation_x27___lam__0(v_ctx_3455_, v_simprocs_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_);
v_res_3466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3466_, 0, _res.v0);
}
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3463_);
lean_dec(v___y_3462_);
lean_dec_ref(v___y_3461_);
lean_dec(v___y_3460_);
lean_dec_ref(v___y_3459_);
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
return v_res_3466_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_dsimpLocation_x27___lam__1(lean_object* v_hypotheses_3467_, lean_object* v_ctx_3468_, lean_object* v_simprocs_3469_, uint8_t v_type_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v___y_3480_; uint8_t v___y_3481_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getFVarIds(v_hypotheses_3467_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
v___y_3480_ = _res.v0;
v___y_3481_ = _res.v1;
}
if (v___y_3481_ == 0)
{
return l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_dsimpLocation_x27_go___redArg(v_ctx_3468_, v_simprocs_3469_, v___y_3480_, v_type_3470_, v___y_3472_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
}
else
{
uint8_t v_tag_3484_; 
lean_dec_ref(v_simprocs_3469_);
lean_dec_ref(v_ctx_3468_);
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___y_3480_, v_tag_3484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_dsimpLocation_x27___lam__1___boxed(lean_object* v_hypotheses_3485_, lean_object* v_ctx_3486_, lean_object* v_simprocs_3487_, lean_object* v_type_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_){
_start:
{
uint8_t v_type_498__boxed_3498_; lean_object* v_res_3499_; 
v_type_498__boxed_3498_ = lean_unbox(v_type_3488_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_dsimpLocation_x27___lam__1(v_hypotheses_3485_, v_ctx_3486_, v_simprocs_3487_, v_type_498__boxed_3498_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_);
v_res_3499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3499_, 0, _res.v0);
}
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3495_);
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec_ref(v___y_3489_);
return v_res_3499_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_dsimpLocation_x27(lean_object* v_ctx_3500_, lean_object* v_simprocs_3501_, lean_object* v_loc_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_){
_start:
{
if (!lean_is_scalar(v_loc_3502_))
{
lean_object* v_hypotheses_3515_; uint8_t v_type_3516_; lean_object* v___x_3517_; lean_object* v___f_3518_; 
v_hypotheses_3515_ = lean_ctor_get(v_loc_3502_, 0);
lean_inc_ref(v_hypotheses_3515_);
v_type_3516_ = lean_ctor_get_uint8(v_loc_3502_, sizeof(void*)*1);
lean_dec_ref_known(v_loc_3502_, 1);
v___x_3517_ = lean_box(v_type_3516_);
v___f_3518_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_dsimpLocation_x27___lam__1___boxed), 13, 4);
lean_closure_set(v___f_3518_, 0, v_hypotheses_3515_);
lean_closure_set(v___f_3518_, 1, v_ctx_3500_);
lean_closure_set(v___f_3518_, 2, v_simprocs_3501_);
lean_closure_set(v___f_3518_, 3, v___x_3517_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_3518_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_);
}
else
{
lean_object* v___f_3512_; 
v___f_3512_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_dsimpLocation_x27___lam__0___boxed), 11, 2);
lean_closure_set(v___f_3512_, 0, v_ctx_3500_);
lean_closure_set(v___f_3512_, 1, v_simprocs_3501_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_3512_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_dsimpLocation_x27___boxed(lean_object* v_ctx_3521_, lean_object* v_simprocs_3522_, lean_object* v_loc_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_, lean_object* v_a_3532_){
_start:
{
lean_object* v_res_3533_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_dsimpLocation_x27(v_ctx_3521_, v_simprocs_3522_, v_loc_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_, v_a_3528_, v_a_3529_, v_a_3530_, v_a_3531_);
v_res_3533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3533_, 0, _res.v0);
}
lean_dec(v_a_3531_);
lean_dec_ref(v_a_3530_);
lean_dec(v_a_3529_);
lean_dec_ref(v_a_3528_);
lean_dec(v_a_3527_);
lean_dec_ref(v_a_3526_);
lean_dec(v_a_3525_);
lean_dec_ref(v_a_3524_);
return v_res_3533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalDSimpTrace___lam__0(uint8_t v___x_3538_, lean_object* v_stx_3539_, uint8_t v___x_3540_, lean_object* v___x_3541_, lean_object* v___x_3542_, lean_object* v___x_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_){
_start:
{
if (v___x_3538_ == 0)
{
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3555_; lean_object* v_tk_3556_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; lean_object* v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3598_; lean_object* v___y_3599_; lean_object* v___y_3600_; lean_object* v___y_3601_; lean_object* v___y_3602_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3615_; lean_object* v___y_3616_; lean_object* v_stx_3617_; lean_object* v___y_3618_; lean_object* v___y_3619_; lean_object* v___y_3620_; lean_object* v___y_3621_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3624_; lean_object* v___y_3625_; lean_object* v___y_3642_; lean_object* v___y_3643_; lean_object* v___y_3644_; lean_object* v___y_3645_; lean_object* v___y_3646_; lean_object* v___y_3647_; lean_object* v___y_3648_; lean_object* v___y_3649_; lean_object* v___y_3650_; lean_object* v___y_3651_; lean_object* v___y_3652_; lean_object* v___y_3653_; lean_object* v___y_3654_; lean_object* v___y_3655_; lean_object* v___y_3656_; lean_object* v___y_3657_; lean_object* v___y_3658_; lean_object* v___y_3659_; lean_object* v___y_3660_; lean_object* v___y_3661_; lean_object* v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3669_; lean_object* v___y_3670_; lean_object* v___y_3671_; lean_object* v___y_3672_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v___y_3675_; lean_object* v___y_3676_; lean_object* v___y_3677_; lean_object* v___y_3678_; lean_object* v___y_3679_; lean_object* v___y_3680_; lean_object* v___y_3681_; lean_object* v___y_3682_; lean_object* v___y_3683_; lean_object* v___y_3684_; lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3695_; lean_object* v___y_3696_; lean_object* v___y_3697_; lean_object* v___y_3698_; lean_object* v___y_3699_; lean_object* v___y_3700_; lean_object* v___y_3701_; lean_object* v___y_3702_; lean_object* v___y_3703_; lean_object* v___y_3704_; lean_object* v___y_3705_; lean_object* v___y_3706_; lean_object* v___y_3707_; lean_object* v___y_3708_; lean_object* v___y_3709_; lean_object* v___y_3710_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___y_3726_; lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v___y_3729_; lean_object* v___y_3730_; lean_object* v___y_3731_; lean_object* v___y_3732_; lean_object* v___y_3733_; lean_object* v___y_3734_; lean_object* v___y_3735_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3754_; lean_object* v___y_3755_; lean_object* v___y_3756_; lean_object* v___y_3757_; lean_object* v___y_3758_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3763_; lean_object* v___y_3764_; lean_object* v___y_3765_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; lean_object* v___y_3785_; lean_object* v___y_3786_; lean_object* v___y_3787_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v___y_3812_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v_args_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___x_3876_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v_o_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v___y_3886_; lean_object* v___y_3887_; lean_object* v___y_3888_; lean_object* v___y_3889_; lean_object* v___y_3890_; lean_object* v_bang_3907_; lean_object* v___y_3908_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3915_; lean_object* v___x_3937_; uint8_t v___x_3938_; 
v___x_3555_ = lean_unsigned_to_nat(0u);
v_tk_3556_ = l_Lean_Syntax_getArg(v_stx_3539_, v___x_3555_);
v___x_3876_ = lean_unsigned_to_nat(1u);
v___x_3937_ = l_Lean_Syntax_getArg(v_stx_3539_, v___x_3876_);
v___x_3938_ = l_Lean_Syntax_isNone(v___x_3937_);
if (v___x_3938_ == 0)
{
uint8_t v___x_3939_; 
lean_inc(v___x_3937_);
v___x_3939_ = l_Lean_Syntax_matchesNull(v___x_3937_, v___x_3876_);
if (v___x_3939_ == 0)
{
lean_dec(v___x_3937_);
lean_dec(v_tk_3556_);
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_bang_3942_; lean_object* v___x_3943_; 
v_bang_3942_ = l_Lean_Syntax_getArg(v___x_3937_, v___x_3555_);
lean_dec(v___x_3937_);
v___x_3943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3943_, 0, v_bang_3942_);
v_bang_3907_ = v___x_3943_;
v___y_3908_ = v___y_3544_;
v___y_3909_ = v___y_3545_;
v___y_3910_ = v___y_3546_;
v___y_3911_ = v___y_3547_;
v___y_3912_ = v___y_3548_;
v___y_3913_ = v___y_3549_;
v___y_3914_ = v___y_3550_;
v___y_3915_ = v___y_3551_;
goto v___jp_3906_;
}
}
else
{
lean_object* v___x_3944_; 
lean_dec(v___x_3937_);
v___x_3944_ = lean_box(0);
v_bang_3907_ = v___x_3944_;
v___y_3908_ = v___y_3544_;
v___y_3909_ = v___y_3545_;
v___y_3910_ = v___y_3546_;
v___y_3911_ = v___y_3547_;
v___y_3912_ = v___y_3548_;
v___y_3913_ = v___y_3549_;
v___y_3914_ = v___y_3550_;
v___y_3915_ = v___y_3551_;
goto v___jp_3906_;
}
v___jp_3557_:
{
lean_object* v___y_3570_; uint8_t v___y_3571_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_dsimpLocation_x27(v___y_3568_, v___y_3567_, v___y_3569_, v___y_3566_, v___y_3565_, v___y_3561_, v___y_3562_, v___y_3564_, v___y_3560_, v___y_3563_, v___y_3558_);
v___y_3570_ = _res.v0;
v___y_3571_ = _res.v1;
}
if (v___y_3571_ == 0)
{
lean_object* v_usedTheorems_3572_; lean_object* v_diag_3573_; lean_object* v___x_3575_; uint8_t v_isShared_3576_; uint8_t v_isSharedCheck_3595_; 
v_usedTheorems_3572_ = lean_ctor_get(v___y_3570_, 0);
v_diag_3573_ = lean_ctor_get(v___y_3570_, 1);
v_isSharedCheck_3595_ = !lean_is_exclusive(v___y_3570_);
if (v_isSharedCheck_3595_ == 0)
{
v___x_3575_ = v___y_3570_;
v_isShared_3576_ = v_isSharedCheck_3595_;
goto v_resetjp_3574_;
}
else
{
lean_inc(v_diag_3573_);
lean_inc(v_usedTheorems_3572_);
lean_dec(v___y_3570_);
v___x_3575_ = lean_box(0);
v_isShared_3576_ = v_isSharedCheck_3595_;
goto v_resetjp_3574_;
}
v_resetjp_3574_:
{
lean_object* v___y_3577_; uint8_t v___y_3578_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpCallStx(v___y_3559_, v_usedTheorems_3572_, v___y_3564_, v___y_3560_, v___y_3563_, v___y_3558_);
v___y_3577_ = _res.v0;
v___y_3578_ = _res.v1;
}
lean_dec_ref(v_usedTheorems_3572_);
if (v___y_3578_ == 0)
{
lean_object* v_ref_3579_; lean_object* v___x_3580_; lean_object* v___x_3582_; 
v_ref_3579_ = lean_ctor_get(v___y_3563_, 2);
v___x_3580_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__1));
if (v_isShared_3576_ == 0)
{
lean_ctor_set(v___x_3575_, 1, v___y_3577_);
lean_ctor_set(v___x_3575_, 0, v___x_3580_);
v___x_3582_ = v___x_3575_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3593_; 
v_reuseFailAlloc_3593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3593_, 0, v___x_3580_);
lean_ctor_set(v_reuseFailAlloc_3593_, 1, v___y_3577_);
v___x_3582_ = v_reuseFailAlloc_3593_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; uint8_t v___x_3587_; lean_object* v___x_3588_; lean_object* v___y_3589_; uint8_t v___y_3590_; 
v___x_3583_ = lean_box(0);
v___x_3584_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3584_, 0, v___x_3582_);
lean_ctor_set(v___x_3584_, 1, v___x_3583_);
lean_ctor_set(v___x_3584_, 2, v___x_3583_);
lean_ctor_set(v___x_3584_, 3, v___x_3583_);
lean_ctor_set(v___x_3584_, 4, v___x_3583_);
lean_ctor_set(v___x_3584_, 5, v___x_3583_);
lean_inc(v_ref_3579_);
v___x_3585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3585_, 0, v_ref_3579_);
v___x_3586_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__2));
v___x_3587_ = 4;
v___x_3588_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_3556_, v___x_3584_, v___x_3585_, v___x_3586_, v___x_3583_, v___x_3587_, v___x_3588_, v___y_3563_, v___y_3558_);
v___y_3589_ = _res.v0;
v___y_3590_ = _res.v1;
}
if (v___y_3590_ == 0)
{
uint8_t v_tag_3591_; 
lean_dec(v___y_3589_);
v_tag_3591_ = 0;
struct lean_results_1 _res = {v_diag_3573_, v_tag_3591_};
return _res;
}
else
{
uint8_t v_tag_3592_; 
lean_dec_ref(v_diag_3573_);
v_tag_3592_ = 1;
struct lean_results_1 _res = {v___y_3589_, v_tag_3592_};
return _res;
}
}
}
else
{
uint8_t v_tag_3594_; 
lean_del_object(v___x_3575_);
lean_dec_ref(v_diag_3573_);
lean_dec(v_tk_3556_);
v_tag_3594_ = 1;
struct lean_results_1 _res = {v___y_3577_, v_tag_3594_};
return _res;
}
}
}
else
{
uint8_t v_tag_3596_; 
lean_dec(v___y_3559_);
lean_dec(v_tk_3556_);
v_tag_3596_ = 1;
struct lean_results_1 _res = {v___y_3570_, v_tag_3596_};
return _res;
}
}
v___jp_3597_:
{
if (!lean_is_scalar(v___y_3603_))
{
lean_object* v_val_3612_; lean_object* v___x_3613_; 
v_val_3612_ = lean_ctor_get(v___y_3603_, 0);
lean_inc(v_val_3612_);
lean_dec_ref_known(v___y_3603_, 1);
v___x_3613_ = l_Lean_Elab_Tactic_expandLocation(v_val_3612_);
lean_dec(v_val_3612_);
v___y_3558_ = v___y_3598_;
v___y_3559_ = v___y_3599_;
v___y_3560_ = v___y_3601_;
v___y_3561_ = v___y_3600_;
v___y_3562_ = v___y_3602_;
v___y_3563_ = v___y_3604_;
v___y_3564_ = v___y_3605_;
v___y_3565_ = v___y_3607_;
v___y_3566_ = v___y_3606_;
v___y_3567_ = v___y_3608_;
v___y_3568_ = v___y_3609_;
v___y_3569_ = v___x_3613_;
goto v___jp_3557_;
}
else
{
lean_object* v___x_3610_; lean_object* v___x_3611_; 
v___x_3610_ = ((lean_object*)(l_Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig___redArg___closed__0));
v___x_3611_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_3611_, 0, v___x_3610_);
lean_ctor_set_uint8(v___x_3611_, sizeof(void*)*1, v___x_3540_);
v___y_3558_ = v___y_3598_;
v___y_3559_ = v___y_3599_;
v___y_3560_ = v___y_3601_;
v___y_3561_ = v___y_3600_;
v___y_3562_ = v___y_3602_;
v___y_3563_ = v___y_3604_;
v___y_3564_ = v___y_3605_;
v___y_3565_ = v___y_3607_;
v___y_3566_ = v___y_3606_;
v___y_3567_ = v___y_3608_;
v___y_3568_ = v___y_3609_;
v___y_3569_ = v___x_3611_;
goto v___jp_3557_;
}
}
v___jp_3614_:
{
uint8_t v___x_3626_; uint8_t v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___y_3633_; uint8_t v___y_3634_; 
v___x_3626_ = 0;
v___x_3627_ = 2;
v___x_3628_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__3));
v___x_3629_ = lean_box(v___x_3626_);
v___x_3630_ = lean_box(v___x_3627_);
v___x_3631_ = lean_box(v___x_3626_);
lean_inc(v_stx_3617_);
v___x_3632_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_mkSimpContext___boxed), 14, 5);
lean_closure_set(v___x_3632_, 0, v_stx_3617_);
lean_closure_set(v___x_3632_, 1, v___x_3629_);
lean_closure_set(v___x_3632_, 2, v___x_3630_);
lean_closure_set(v___x_3632_, 3, v___x_3631_);
lean_closure_set(v___x_3632_, 4, v___x_3628_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withMainContext___redArg(v___x_3632_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_);
v___y_3633_ = _res.v0;
v___y_3634_ = _res.v1;
}
if (v___y_3634_ == 0)
{
if (!lean_is_scalar(v___y_3615_))
{
lean_object* v_ctx_3637_; lean_object* v_simprocs_3638_; lean_object* v___x_3639_; 
lean_dec_ref_known(v___y_3615_, 1);
v_ctx_3637_ = lean_ctor_get(v___y_3633_, 0);
lean_inc_ref(v_ctx_3637_);
v_simprocs_3638_ = lean_ctor_get(v___y_3633_, 1);
lean_inc_ref(v_simprocs_3638_);
lean_dec(v___y_3633_);
v___x_3639_ = l_Lean_Meta_Simp_Context_setAutoUnfold(v_ctx_3637_);
v___y_3598_ = v___y_3625_;
v___y_3599_ = v_stx_3617_;
v___y_3600_ = v___y_3620_;
v___y_3601_ = v___y_3623_;
v___y_3602_ = v___y_3621_;
v___y_3603_ = v___y_3616_;
v___y_3604_ = v___y_3624_;
v___y_3605_ = v___y_3622_;
v___y_3606_ = v___y_3618_;
v___y_3607_ = v___y_3619_;
v___y_3608_ = v_simprocs_3638_;
v___y_3609_ = v___x_3639_;
goto v___jp_3597_;
}
else
{
lean_object* v_ctx_3635_; lean_object* v_simprocs_3636_; 
v_ctx_3635_ = lean_ctor_get(v___y_3633_, 0);
lean_inc_ref(v_ctx_3635_);
v_simprocs_3636_ = lean_ctor_get(v___y_3633_, 1);
lean_inc_ref(v_simprocs_3636_);
lean_dec(v___y_3633_);
v___y_3598_ = v___y_3625_;
v___y_3599_ = v_stx_3617_;
v___y_3600_ = v___y_3620_;
v___y_3601_ = v___y_3623_;
v___y_3602_ = v___y_3621_;
v___y_3603_ = v___y_3616_;
v___y_3604_ = v___y_3624_;
v___y_3605_ = v___y_3622_;
v___y_3606_ = v___y_3618_;
v___y_3607_ = v___y_3619_;
v___y_3608_ = v_simprocs_3636_;
v___y_3609_ = v_ctx_3635_;
goto v___jp_3597_;
}
}
else
{
uint8_t v_tag_3640_; 
lean_dec(v_stx_3617_);
lean_dec(v___y_3616_);
lean_dec(v___y_3615_);
lean_dec(v_tk_3556_);
v_tag_3640_ = 1;
struct lean_results_1 _res = {v___y_3633_, v_tag_3640_};
return _res;
}
}
v___jp_3641_:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; 
lean_inc_ref(v___y_3650_);
v___x_3662_ = l_Array_append___redArg(v___y_3650_, v___y_3661_);
lean_dec_ref(v___y_3661_);
lean_inc(v___y_3642_);
lean_inc(v___y_3655_);
v___x_3663_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3663_, 0, v___y_3655_);
lean_ctor_set(v___x_3663_, 1, v___y_3642_);
lean_ctor_set(v___x_3663_, 2, v___x_3662_);
v___x_3664_ = l_Lean_Syntax_node6(v___y_3655_, v___y_3657_, v___y_3648_, v___y_3649_, v___y_3659_, v___y_3645_, v___y_3647_, v___x_3663_);
v___y_3615_ = v___y_3653_;
v___y_3616_ = v___y_3656_;
v_stx_3617_ = v___x_3664_;
v___y_3618_ = v___y_3652_;
v___y_3619_ = v___y_3646_;
v___y_3620_ = v___y_3660_;
v___y_3621_ = v___y_3644_;
v___y_3622_ = v___y_3651_;
v___y_3623_ = v___y_3654_;
v___y_3624_ = v___y_3643_;
v___y_3625_ = v___y_3658_;
goto v___jp_3614_;
}
v___jp_3665_:
{
lean_object* v___x_3685_; lean_object* v___x_3686_; 
lean_inc_ref(v___y_3673_);
v___x_3685_ = l_Array_append___redArg(v___y_3673_, v___y_3684_);
lean_dec_ref(v___y_3684_);
lean_inc(v___y_3666_);
lean_inc(v___y_3677_);
v___x_3686_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3686_, 0, v___y_3677_);
lean_ctor_set(v___x_3686_, 1, v___y_3666_);
lean_ctor_set(v___x_3686_, 2, v___x_3685_);
if (!lean_is_scalar(v___y_3679_))
{
lean_object* v_val_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
v_val_3688_ = lean_ctor_get(v___y_3679_, 0);
v___x_3689_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
lean_inc(v_val_3688_);
v___x_3690_ = lean_array_push(v___x_3689_, v_val_3688_);
v___y_3642_ = v___y_3666_;
v___y_3643_ = v___y_3667_;
v___y_3644_ = v___y_3668_;
v___y_3645_ = v___y_3669_;
v___y_3646_ = v___y_3670_;
v___y_3647_ = v___x_3686_;
v___y_3648_ = v___y_3671_;
v___y_3649_ = v___y_3672_;
v___y_3650_ = v___y_3673_;
v___y_3651_ = v___y_3674_;
v___y_3652_ = v___y_3675_;
v___y_3653_ = v___y_3678_;
v___y_3654_ = v___y_3676_;
v___y_3655_ = v___y_3677_;
v___y_3656_ = v___y_3679_;
v___y_3657_ = v___y_3680_;
v___y_3658_ = v___y_3681_;
v___y_3659_ = v___y_3683_;
v___y_3660_ = v___y_3682_;
v___y_3661_ = v___x_3690_;
goto v___jp_3641_;
}
else
{
lean_object* v___x_3687_; 
v___x_3687_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_3642_ = v___y_3666_;
v___y_3643_ = v___y_3667_;
v___y_3644_ = v___y_3668_;
v___y_3645_ = v___y_3669_;
v___y_3646_ = v___y_3670_;
v___y_3647_ = v___x_3686_;
v___y_3648_ = v___y_3671_;
v___y_3649_ = v___y_3672_;
v___y_3650_ = v___y_3673_;
v___y_3651_ = v___y_3674_;
v___y_3652_ = v___y_3675_;
v___y_3653_ = v___y_3678_;
v___y_3654_ = v___y_3676_;
v___y_3655_ = v___y_3677_;
v___y_3656_ = v___y_3679_;
v___y_3657_ = v___y_3680_;
v___y_3658_ = v___y_3681_;
v___y_3659_ = v___y_3683_;
v___y_3660_ = v___y_3682_;
v___y_3661_ = v___x_3687_;
goto v___jp_3641_;
}
}
v___jp_3691_:
{
lean_object* v___x_3711_; lean_object* v___x_3712_; 
lean_inc_ref(v___y_3699_);
v___x_3711_ = l_Array_append___redArg(v___y_3699_, v___y_3710_);
lean_dec_ref(v___y_3710_);
lean_inc(v___y_3692_);
lean_inc(v___y_3702_);
v___x_3712_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3712_, 0, v___y_3702_);
lean_ctor_set(v___x_3712_, 1, v___y_3692_);
lean_ctor_set(v___x_3712_, 2, v___x_3711_);
if (lean_obj_tag(v___y_3695_) == 1)
{
lean_object* v_val_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; 
v_val_3713_ = lean_ctor_get(v___y_3695_, 0);
lean_inc(v_val_3713_);
lean_dec_ref_known(v___y_3695_, 1);
v___x_3714_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
lean_inc_n(v___y_3702_, 3);
v___x_3715_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3715_, 0, v___y_3702_);
lean_ctor_set(v___x_3715_, 1, v___x_3714_);
lean_inc_ref(v___y_3699_);
v___x_3716_ = l_Array_append___redArg(v___y_3699_, v_val_3713_);
lean_dec(v_val_3713_);
lean_inc(v___y_3692_);
v___x_3717_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3717_, 0, v___y_3702_);
lean_ctor_set(v___x_3717_, 1, v___y_3692_);
lean_ctor_set(v___x_3717_, 2, v___x_3716_);
v___x_3718_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_3719_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3719_, 0, v___y_3702_);
lean_ctor_set(v___x_3719_, 1, v___x_3718_);
v___x_3720_ = l_Array_mkArray3___redArg(v___x_3715_, v___x_3717_, v___x_3719_);
v___y_3666_ = v___y_3692_;
v___y_3667_ = v___y_3693_;
v___y_3668_ = v___y_3694_;
v___y_3669_ = v___x_3712_;
v___y_3670_ = v___y_3696_;
v___y_3671_ = v___y_3697_;
v___y_3672_ = v___y_3698_;
v___y_3673_ = v___y_3699_;
v___y_3674_ = v___y_3700_;
v___y_3675_ = v___y_3701_;
v___y_3676_ = v___y_3703_;
v___y_3677_ = v___y_3702_;
v___y_3678_ = v___y_3704_;
v___y_3679_ = v___y_3705_;
v___y_3680_ = v___y_3706_;
v___y_3681_ = v___y_3707_;
v___y_3682_ = v___y_3709_;
v___y_3683_ = v___y_3708_;
v___y_3684_ = v___x_3720_;
goto v___jp_3665_;
}
else
{
lean_object* v___x_3721_; 
lean_dec(v___y_3695_);
v___x_3721_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_3666_ = v___y_3692_;
v___y_3667_ = v___y_3693_;
v___y_3668_ = v___y_3694_;
v___y_3669_ = v___x_3712_;
v___y_3670_ = v___y_3696_;
v___y_3671_ = v___y_3697_;
v___y_3672_ = v___y_3698_;
v___y_3673_ = v___y_3699_;
v___y_3674_ = v___y_3700_;
v___y_3675_ = v___y_3701_;
v___y_3676_ = v___y_3703_;
v___y_3677_ = v___y_3702_;
v___y_3678_ = v___y_3704_;
v___y_3679_ = v___y_3705_;
v___y_3680_ = v___y_3706_;
v___y_3681_ = v___y_3707_;
v___y_3682_ = v___y_3709_;
v___y_3683_ = v___y_3708_;
v___y_3684_ = v___x_3721_;
goto v___jp_3665_;
}
}
v___jp_3722_:
{
lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; 
lean_inc_ref(v___y_3740_);
v___x_3743_ = l_Array_append___redArg(v___y_3740_, v___y_3742_);
lean_dec_ref(v___y_3742_);
lean_inc(v___y_3726_);
lean_inc(v___y_3723_);
v___x_3744_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3744_, 0, v___y_3723_);
lean_ctor_set(v___x_3744_, 1, v___y_3726_);
lean_ctor_set(v___x_3744_, 2, v___x_3743_);
v___x_3745_ = l_Lean_Syntax_node6(v___y_3723_, v___y_3737_, v___y_3734_, v___y_3728_, v___y_3739_, v___y_3741_, v___y_3729_, v___x_3744_);
v___y_3615_ = v___y_3732_;
v___y_3616_ = v___y_3735_;
v_stx_3617_ = v___x_3745_;
v___y_3618_ = v___y_3731_;
v___y_3619_ = v___y_3727_;
v___y_3620_ = v___y_3738_;
v___y_3621_ = v___y_3725_;
v___y_3622_ = v___y_3730_;
v___y_3623_ = v___y_3733_;
v___y_3624_ = v___y_3724_;
v___y_3625_ = v___y_3736_;
goto v___jp_3614_;
}
v___jp_3746_:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; 
lean_inc_ref(v___y_3763_);
v___x_3766_ = l_Array_append___redArg(v___y_3763_, v___y_3765_);
lean_dec_ref(v___y_3765_);
lean_inc(v___y_3750_);
lean_inc(v___y_3747_);
v___x_3767_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3767_, 0, v___y_3747_);
lean_ctor_set(v___x_3767_, 1, v___y_3750_);
lean_ctor_set(v___x_3767_, 2, v___x_3766_);
if (!lean_is_scalar(v___y_3758_))
{
lean_object* v_val_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; 
v_val_3769_ = lean_ctor_get(v___y_3758_, 0);
v___x_3770_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
lean_inc(v_val_3769_);
v___x_3771_ = lean_array_push(v___x_3770_, v_val_3769_);
v___y_3723_ = v___y_3747_;
v___y_3724_ = v___y_3748_;
v___y_3725_ = v___y_3749_;
v___y_3726_ = v___y_3750_;
v___y_3727_ = v___y_3751_;
v___y_3728_ = v___y_3752_;
v___y_3729_ = v___x_3767_;
v___y_3730_ = v___y_3753_;
v___y_3731_ = v___y_3754_;
v___y_3732_ = v___y_3755_;
v___y_3733_ = v___y_3756_;
v___y_3734_ = v___y_3757_;
v___y_3735_ = v___y_3758_;
v___y_3736_ = v___y_3759_;
v___y_3737_ = v___y_3761_;
v___y_3738_ = v___y_3760_;
v___y_3739_ = v___y_3762_;
v___y_3740_ = v___y_3763_;
v___y_3741_ = v___y_3764_;
v___y_3742_ = v___x_3771_;
goto v___jp_3722_;
}
else
{
lean_object* v___x_3768_; 
v___x_3768_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_3723_ = v___y_3747_;
v___y_3724_ = v___y_3748_;
v___y_3725_ = v___y_3749_;
v___y_3726_ = v___y_3750_;
v___y_3727_ = v___y_3751_;
v___y_3728_ = v___y_3752_;
v___y_3729_ = v___x_3767_;
v___y_3730_ = v___y_3753_;
v___y_3731_ = v___y_3754_;
v___y_3732_ = v___y_3755_;
v___y_3733_ = v___y_3756_;
v___y_3734_ = v___y_3757_;
v___y_3735_ = v___y_3758_;
v___y_3736_ = v___y_3759_;
v___y_3737_ = v___y_3761_;
v___y_3738_ = v___y_3760_;
v___y_3739_ = v___y_3762_;
v___y_3740_ = v___y_3763_;
v___y_3741_ = v___y_3764_;
v___y_3742_ = v___x_3768_;
goto v___jp_3722_;
}
}
v___jp_3772_:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
lean_inc_ref(v___y_3790_);
v___x_3792_ = l_Array_append___redArg(v___y_3790_, v___y_3791_);
lean_dec_ref(v___y_3791_);
lean_inc(v___y_3776_);
lean_inc(v___y_3773_);
v___x_3793_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3793_, 0, v___y_3773_);
lean_ctor_set(v___x_3793_, 1, v___y_3776_);
lean_ctor_set(v___x_3793_, 2, v___x_3792_);
if (lean_obj_tag(v___y_3777_) == 1)
{
lean_object* v_val_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; 
v_val_3794_ = lean_ctor_get(v___y_3777_, 0);
lean_inc(v_val_3794_);
lean_dec_ref_known(v___y_3777_, 1);
v___x_3795_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__4));
lean_inc_n(v___y_3773_, 3);
v___x_3796_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3796_, 0, v___y_3773_);
lean_ctor_set(v___x_3796_, 1, v___x_3795_);
lean_inc_ref(v___y_3790_);
v___x_3797_ = l_Array_append___redArg(v___y_3790_, v_val_3794_);
lean_dec(v_val_3794_);
lean_inc(v___y_3776_);
v___x_3798_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3798_, 0, v___y_3773_);
lean_ctor_set(v___x_3798_, 1, v___y_3776_);
lean_ctor_set(v___x_3798_, 2, v___x_3797_);
v___x_3799_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__6));
v___x_3800_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3800_, 0, v___y_3773_);
lean_ctor_set(v___x_3800_, 1, v___x_3799_);
v___x_3801_ = l_Array_mkArray3___redArg(v___x_3796_, v___x_3798_, v___x_3800_);
v___y_3747_ = v___y_3773_;
v___y_3748_ = v___y_3774_;
v___y_3749_ = v___y_3775_;
v___y_3750_ = v___y_3776_;
v___y_3751_ = v___y_3778_;
v___y_3752_ = v___y_3779_;
v___y_3753_ = v___y_3780_;
v___y_3754_ = v___y_3781_;
v___y_3755_ = v___y_3782_;
v___y_3756_ = v___y_3783_;
v___y_3757_ = v___y_3784_;
v___y_3758_ = v___y_3785_;
v___y_3759_ = v___y_3786_;
v___y_3760_ = v___y_3788_;
v___y_3761_ = v___y_3787_;
v___y_3762_ = v___y_3789_;
v___y_3763_ = v___y_3790_;
v___y_3764_ = v___x_3793_;
v___y_3765_ = v___x_3801_;
goto v___jp_3746_;
}
else
{
lean_object* v___x_3802_; 
lean_dec(v___y_3777_);
v___x_3802_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_3747_ = v___y_3773_;
v___y_3748_ = v___y_3774_;
v___y_3749_ = v___y_3775_;
v___y_3750_ = v___y_3776_;
v___y_3751_ = v___y_3778_;
v___y_3752_ = v___y_3779_;
v___y_3753_ = v___y_3780_;
v___y_3754_ = v___y_3781_;
v___y_3755_ = v___y_3782_;
v___y_3756_ = v___y_3783_;
v___y_3757_ = v___y_3784_;
v___y_3758_ = v___y_3785_;
v___y_3759_ = v___y_3786_;
v___y_3760_ = v___y_3788_;
v___y_3761_ = v___y_3787_;
v___y_3762_ = v___y_3789_;
v___y_3763_ = v___y_3790_;
v___y_3764_ = v___x_3793_;
v___y_3765_ = v___x_3802_;
goto v___jp_3746_;
}
}
v___jp_3803_:
{
if (!lean_is_scalar(v___y_3812_))
{
lean_object* v_ref_3833_; uint8_t v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v_ref_3833_ = lean_ctor_get(v___y_3804_, 2);
v___x_3834_ = 0;
v___x_3835_ = l_Lean_SourceInfo_fromRef(v_ref_3833_, v___x_3834_);
v___x_3836_ = ((lean_object*)(l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__1));
v___x_3837_ = l_Lean_Name_mkStr4(v___x_3541_, v___x_3542_, v___x_3543_, v___x_3836_);
v___x_3838_ = l_Lean_SourceInfo_fromRef(v_tk_3556_, v___x_3540_);
v___x_3839_ = ((lean_object*)(l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__2));
v___x_3840_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3838_);
lean_ctor_set(v___x_3840_, 1, v___x_3839_);
v___x_3841_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_3842_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
lean_inc(v___x_3835_);
v___x_3843_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3843_, 0, v___x_3835_);
lean_ctor_set(v___x_3843_, 1, v___x_3841_);
lean_ctor_set(v___x_3843_, 2, v___x_3842_);
if (lean_obj_tag(v___y_3806_) == 1)
{
lean_object* v_val_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; 
v_val_3844_ = lean_ctor_get(v___y_3806_, 0);
lean_inc(v_val_3844_);
lean_dec_ref_known(v___y_3806_, 1);
v___x_3845_ = l_Lean_SourceInfo_fromRef(v_val_3844_, v___x_3540_);
lean_dec(v_val_3844_);
v___x_3846_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_3847_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3845_);
lean_ctor_set(v___x_3847_, 1, v___x_3846_);
v___x_3848_ = l_Array_mkArray1___redArg(v___x_3847_);
v___y_3773_ = v___x_3835_;
v___y_3774_ = v___y_3804_;
v___y_3775_ = v___y_3805_;
v___y_3776_ = v___x_3841_;
v___y_3777_ = v___y_3807_;
v___y_3778_ = v___y_3808_;
v___y_3779_ = v___y_3809_;
v___y_3780_ = v___y_3810_;
v___y_3781_ = v___y_3811_;
v___y_3782_ = v___y_3812_;
v___y_3783_ = v___y_3813_;
v___y_3784_ = v___x_3840_;
v___y_3785_ = v___y_3816_;
v___y_3786_ = v___y_3814_;
v___y_3787_ = v___x_3837_;
v___y_3788_ = v___y_3815_;
v___y_3789_ = v___x_3843_;
v___y_3790_ = v___x_3842_;
v___y_3791_ = v___x_3848_;
goto v___jp_3772_;
}
else
{
lean_object* v___x_3849_; 
lean_dec(v___y_3806_);
v___x_3849_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_3773_ = v___x_3835_;
v___y_3774_ = v___y_3804_;
v___y_3775_ = v___y_3805_;
v___y_3776_ = v___x_3841_;
v___y_3777_ = v___y_3807_;
v___y_3778_ = v___y_3808_;
v___y_3779_ = v___y_3809_;
v___y_3780_ = v___y_3810_;
v___y_3781_ = v___y_3811_;
v___y_3782_ = v___y_3812_;
v___y_3783_ = v___y_3813_;
v___y_3784_ = v___x_3840_;
v___y_3785_ = v___y_3816_;
v___y_3786_ = v___y_3814_;
v___y_3787_ = v___x_3837_;
v___y_3788_ = v___y_3815_;
v___y_3789_ = v___x_3843_;
v___y_3790_ = v___x_3842_;
v___y_3791_ = v___x_3849_;
goto v___jp_3772_;
}
}
else
{
lean_object* v_ref_3817_; uint8_t v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; 
v_ref_3817_ = lean_ctor_get(v___y_3804_, 2);
v___x_3818_ = 0;
v___x_3819_ = l_Lean_SourceInfo_fromRef(v_ref_3817_, v___x_3818_);
v___x_3820_ = ((lean_object*)(l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__0));
v___x_3821_ = l_Lean_Name_mkStr4(v___x_3541_, v___x_3542_, v___x_3543_, v___x_3820_);
v___x_3822_ = l_Lean_SourceInfo_fromRef(v_tk_3556_, v___x_3540_);
v___x_3823_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3822_);
lean_ctor_set(v___x_3823_, 1, v___x_3820_);
v___x_3824_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__3));
v___x_3825_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_evalSimpTrace_spec__2___redArg___closed__4);
lean_inc(v___x_3819_);
v___x_3826_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3826_, 0, v___x_3819_);
lean_ctor_set(v___x_3826_, 1, v___x_3824_);
lean_ctor_set(v___x_3826_, 2, v___x_3825_);
if (lean_obj_tag(v___y_3806_) == 1)
{
lean_object* v_val_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; 
v_val_3827_ = lean_ctor_get(v___y_3806_, 0);
lean_inc(v_val_3827_);
lean_dec_ref_known(v___y_3806_, 1);
v___x_3828_ = l_Lean_SourceInfo_fromRef(v_val_3827_, v___x_3540_);
lean_dec(v_val_3827_);
v___x_3829_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__8));
v___x_3830_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3830_, 0, v___x_3828_);
lean_ctor_set(v___x_3830_, 1, v___x_3829_);
v___x_3831_ = l_Array_mkArray1___redArg(v___x_3830_);
v___y_3692_ = v___x_3824_;
v___y_3693_ = v___y_3804_;
v___y_3694_ = v___y_3805_;
v___y_3695_ = v___y_3807_;
v___y_3696_ = v___y_3808_;
v___y_3697_ = v___x_3823_;
v___y_3698_ = v___y_3809_;
v___y_3699_ = v___x_3825_;
v___y_3700_ = v___y_3810_;
v___y_3701_ = v___y_3811_;
v___y_3702_ = v___x_3819_;
v___y_3703_ = v___y_3813_;
v___y_3704_ = v___y_3812_;
v___y_3705_ = v___y_3816_;
v___y_3706_ = v___x_3821_;
v___y_3707_ = v___y_3814_;
v___y_3708_ = v___x_3826_;
v___y_3709_ = v___y_3815_;
v___y_3710_ = v___x_3831_;
goto v___jp_3691_;
}
else
{
lean_object* v___x_3832_; 
lean_dec(v___y_3806_);
v___x_3832_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__7));
v___y_3692_ = v___x_3824_;
v___y_3693_ = v___y_3804_;
v___y_3694_ = v___y_3805_;
v___y_3695_ = v___y_3807_;
v___y_3696_ = v___y_3808_;
v___y_3697_ = v___x_3823_;
v___y_3698_ = v___y_3809_;
v___y_3699_ = v___x_3825_;
v___y_3700_ = v___y_3810_;
v___y_3701_ = v___y_3811_;
v___y_3702_ = v___x_3819_;
v___y_3703_ = v___y_3813_;
v___y_3704_ = v___y_3812_;
v___y_3705_ = v___y_3816_;
v___y_3706_ = v___x_3821_;
v___y_3707_ = v___y_3814_;
v___y_3708_ = v___x_3826_;
v___y_3709_ = v___y_3815_;
v___y_3710_ = v___x_3832_;
goto v___jp_3691_;
}
}
}
v___jp_3850_:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3864_ = lean_unsigned_to_nat(3u);
v___x_3865_ = l_Lean_Syntax_getArg(v___y_3853_, v___x_3864_);
lean_dec(v___y_3853_);
v___x_3866_ = l_Lean_Syntax_getOptional_x3f(v___x_3865_);
lean_dec(v___x_3865_);
if (!lean_is_scalar(v___x_3866_))
{
lean_object* v_val_3868_; lean_object* v___x_3870_; uint8_t v_isShared_3871_; uint8_t v_isSharedCheck_3875_; 
v_val_3868_ = lean_ctor_get(v___x_3866_, 0);
v_isSharedCheck_3875_ = !lean_is_exclusive(v___x_3866_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3870_ = v___x_3866_;
v_isShared_3871_ = v_isSharedCheck_3875_;
goto v_resetjp_3869_;
}
else
{
lean_inc(v_val_3868_);
lean_dec(v___x_3866_);
v___x_3870_ = lean_box(0);
v_isShared_3871_ = v_isSharedCheck_3875_;
goto v_resetjp_3869_;
}
v_resetjp_3869_:
{
lean_object* v___x_3873_; 
if (v_isShared_3871_ == 0)
{
v___x_3873_ = v___x_3870_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v_val_3868_);
v___x_3873_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
v___y_3804_ = v___y_3862_;
v___y_3805_ = v___y_3859_;
v___y_3806_ = v___y_3852_;
v___y_3807_ = v_args_3855_;
v___y_3808_ = v___y_3857_;
v___y_3809_ = v___y_3851_;
v___y_3810_ = v___y_3860_;
v___y_3811_ = v___y_3856_;
v___y_3812_ = v___y_3854_;
v___y_3813_ = v___y_3861_;
v___y_3814_ = v___y_3863_;
v___y_3815_ = v___y_3858_;
v___y_3816_ = v___x_3873_;
goto v___jp_3803_;
}
}
}
else
{
lean_object* v___x_3867_; 
v___x_3867_ = lean_box(0);
v___y_3804_ = v___y_3862_;
v___y_3805_ = v___y_3859_;
v___y_3806_ = v___y_3852_;
v___y_3807_ = v_args_3855_;
v___y_3808_ = v___y_3857_;
v___y_3809_ = v___y_3851_;
v___y_3810_ = v___y_3860_;
v___y_3811_ = v___y_3856_;
v___y_3812_ = v___y_3854_;
v___y_3813_ = v___y_3861_;
v___y_3814_ = v___y_3863_;
v___y_3815_ = v___y_3858_;
v___y_3816_ = v___x_3867_;
goto v___jp_3803_;
}
}
v___jp_3877_:
{
lean_object* v___x_3891_; uint8_t v___x_3892_; 
v___x_3891_ = l_Lean_Syntax_getArg(v___y_3880_, v___y_3881_);
v___x_3892_ = l_Lean_Syntax_isNone(v___x_3891_);
if (v___x_3892_ == 0)
{
uint8_t v___x_3893_; 
lean_inc(v___x_3891_);
v___x_3893_ = l_Lean_Syntax_matchesNull(v___x_3891_, v___x_3876_);
if (v___x_3893_ == 0)
{
lean_dec(v___x_3891_);
lean_dec(v_o_3882_);
lean_dec(v___y_3880_);
lean_dec(v___y_3879_);
lean_dec(v___y_3878_);
lean_dec(v_tk_3556_);
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; uint8_t v___x_3899_; 
v___x_3896_ = l_Lean_Syntax_getArg(v___x_3891_, v___x_3555_);
lean_dec(v___x_3891_);
v___x_3897_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpAllTrace___lam__1___closed__11));
lean_inc_ref(v___x_3543_);
lean_inc_ref(v___x_3542_);
lean_inc_ref(v___x_3541_);
v___x_3898_ = l_Lean_Name_mkStr4(v___x_3541_, v___x_3542_, v___x_3543_, v___x_3897_);
lean_inc(v___x_3896_);
v___x_3899_ = l_Lean_Syntax_isOfKind(v___x_3896_, v___x_3898_);
lean_dec(v___x_3898_);
if (v___x_3899_ == 0)
{
lean_dec(v___x_3896_);
lean_dec(v_o_3882_);
lean_dec(v___y_3880_);
lean_dec(v___y_3879_);
lean_dec(v___y_3878_);
lean_dec(v_tk_3556_);
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3902_; lean_object* v_args_3903_; lean_object* v___x_3904_; 
v___x_3902_ = l_Lean_Syntax_getArg(v___x_3896_, v___x_3876_);
lean_dec(v___x_3896_);
v_args_3903_ = l_Lean_Syntax_getArgs(v___x_3902_);
lean_dec(v___x_3902_);
v___x_3904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3904_, 0, v_args_3903_);
v___y_3851_ = v___y_3878_;
v___y_3852_ = v_o_3882_;
v___y_3853_ = v___y_3880_;
v___y_3854_ = v___y_3879_;
v_args_3855_ = v___x_3904_;
v___y_3856_ = v___y_3883_;
v___y_3857_ = v___y_3884_;
v___y_3858_ = v___y_3885_;
v___y_3859_ = v___y_3886_;
v___y_3860_ = v___y_3887_;
v___y_3861_ = v___y_3888_;
v___y_3862_ = v___y_3889_;
v___y_3863_ = v___y_3890_;
goto v___jp_3850_;
}
}
}
else
{
lean_object* v___x_3905_; 
lean_dec(v___x_3891_);
v___x_3905_ = lean_box(0);
v___y_3851_ = v___y_3878_;
v___y_3852_ = v_o_3882_;
v___y_3853_ = v___y_3880_;
v___y_3854_ = v___y_3879_;
v_args_3855_ = v___x_3905_;
v___y_3856_ = v___y_3883_;
v___y_3857_ = v___y_3884_;
v___y_3858_ = v___y_3885_;
v___y_3859_ = v___y_3886_;
v___y_3860_ = v___y_3887_;
v___y_3861_ = v___y_3888_;
v___y_3862_ = v___y_3889_;
v___y_3863_ = v___y_3890_;
goto v___jp_3850_;
}
}
v___jp_3906_:
{
lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; uint8_t v___x_3920_; 
v___x_3916_ = lean_unsigned_to_nat(2u);
v___x_3917_ = l_Lean_Syntax_getArg(v_stx_3539_, v___x_3916_);
v___x_3918_ = ((lean_object*)(l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___closed__3));
lean_inc_ref(v___x_3543_);
lean_inc_ref(v___x_3542_);
lean_inc_ref(v___x_3541_);
v___x_3919_ = l_Lean_Name_mkStr4(v___x_3541_, v___x_3542_, v___x_3543_, v___x_3918_);
lean_inc(v___x_3917_);
v___x_3920_ = l_Lean_Syntax_isOfKind(v___x_3917_, v___x_3919_);
lean_dec(v___x_3919_);
if (v___x_3920_ == 0)
{
lean_dec(v___x_3917_);
lean_dec(v_bang_3907_);
lean_dec(v_tk_3556_);
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; 
v___x_3923_ = l_Lean_Syntax_getArg(v___x_3917_, v___x_3555_);
v___x_3924_ = ((lean_object*)(l_Lean_Elab_Tactic_evalSimpTrace___lam__2___closed__15));
lean_inc_ref(v___x_3543_);
lean_inc_ref(v___x_3542_);
lean_inc_ref(v___x_3541_);
v___x_3925_ = l_Lean_Name_mkStr4(v___x_3541_, v___x_3542_, v___x_3543_, v___x_3924_);
lean_inc(v___x_3923_);
v___x_3926_ = l_Lean_Syntax_isOfKind(v___x_3923_, v___x_3925_);
lean_dec(v___x_3925_);
if (v___x_3926_ == 0)
{
lean_dec(v___x_3923_);
lean_dec(v___x_3917_);
lean_dec(v_bang_3907_);
lean_dec(v_tk_3556_);
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v___x_3929_; uint8_t v___x_3930_; 
v___x_3929_ = l_Lean_Syntax_getArg(v___x_3917_, v___x_3876_);
v___x_3930_ = l_Lean_Syntax_isNone(v___x_3929_);
if (v___x_3930_ == 0)
{
uint8_t v___x_3931_; 
lean_inc(v___x_3929_);
v___x_3931_ = l_Lean_Syntax_matchesNull(v___x_3929_, v___x_3876_);
if (v___x_3931_ == 0)
{
lean_dec(v___x_3929_);
lean_dec(v___x_3923_);
lean_dec(v___x_3917_);
lean_dec(v_bang_3907_);
lean_dec(v_tk_3556_);
lean_dec_ref(v___x_3543_);
lean_dec_ref(v___x_3542_);
lean_dec_ref(v___x_3541_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_evalSimpTrace_spec__0___redArg();
}
else
{
lean_object* v_o_3934_; lean_object* v___x_3935_; 
v_o_3934_ = l_Lean_Syntax_getArg(v___x_3929_, v___x_3555_);
lean_dec(v___x_3929_);
v___x_3935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3935_, 0, v_o_3934_);
v___y_3878_ = v___x_3923_;
v___y_3879_ = v_bang_3907_;
v___y_3880_ = v___x_3917_;
v___y_3881_ = v___x_3916_;
v_o_3882_ = v___x_3935_;
v___y_3883_ = v___y_3908_;
v___y_3884_ = v___y_3909_;
v___y_3885_ = v___y_3910_;
v___y_3886_ = v___y_3911_;
v___y_3887_ = v___y_3912_;
v___y_3888_ = v___y_3913_;
v___y_3889_ = v___y_3914_;
v___y_3890_ = v___y_3915_;
goto v___jp_3877_;
}
}
else
{
lean_object* v___x_3936_; 
lean_dec(v___x_3929_);
v___x_3936_ = lean_box(0);
v___y_3878_ = v___x_3923_;
v___y_3879_ = v_bang_3907_;
v___y_3880_ = v___x_3917_;
v___y_3881_ = v___x_3916_;
v_o_3882_ = v___x_3936_;
v___y_3883_ = v___y_3908_;
v___y_3884_ = v___y_3909_;
v___y_3885_ = v___y_3910_;
v___y_3886_ = v___y_3911_;
v___y_3887_ = v___y_3912_;
v___y_3888_ = v___y_3913_;
v___y_3889_ = v___y_3914_;
v___y_3890_ = v___y_3915_;
goto v___jp_3877_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___boxed(lean_object* v___x_3945_, lean_object* v_stx_3946_, lean_object* v___x_3947_, lean_object* v___x_3948_, lean_object* v___x_3949_, lean_object* v___x_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_){
_start:
{
uint8_t v___x_6634__boxed_3960_; uint8_t v___x_6635__boxed_3961_; lean_object* v_res_3962_; 
v___x_6634__boxed_3960_ = lean_unbox(v___x_3945_);
v___x_6635__boxed_3961_ = lean_unbox(v___x_3947_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalDSimpTrace___lam__0(v___x_6634__boxed_3960_, v_stx_3946_, v___x_6635__boxed_3961_, v___x_3948_, v___x_3949_, v___x_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v_res_3962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3962_, 0, _res.v0);
}
lean_dec(v___y_3958_);
lean_dec_ref(v___y_3957_);
lean_dec(v___y_3956_);
lean_dec_ref(v___y_3955_);
lean_dec(v___y_3954_);
lean_dec_ref(v___y_3953_);
lean_dec(v___y_3952_);
lean_dec_ref(v___y_3951_);
lean_dec(v_stx_3946_);
return v_res_3962_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_evalDSimpTrace(lean_object* v_stx_3969_, lean_object* v_a_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_){
_start:
{
lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; uint8_t v___x_3983_; uint8_t v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___y_3987_; lean_object* v___x_3988_; 
v___x_3979_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__0));
v___x_3980_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__1));
v___x_3981_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_filterSuggestionsAndLocalsFromSimpConfig_spec__0___closed__2));
v___x_3982_ = ((lean_object*)(l_Lean_Elab_Tactic_evalDSimpTrace___closed__1));
lean_inc(v_stx_3969_);
v___x_3983_ = l_Lean_Syntax_isOfKind(v_stx_3969_, v___x_3982_);
v___x_3984_ = 1;
v___x_3985_ = lean_box(v___x_3983_);
v___x_3986_ = lean_box(v___x_3984_);
v___y_3987_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalDSimpTrace___lam__0___boxed), 15, 6);
lean_closure_set(v___y_3987_, 0, v___x_3985_);
lean_closure_set(v___y_3987_, 1, v_stx_3969_);
lean_closure_set(v___y_3987_, 2, v___x_3986_);
lean_closure_set(v___y_3987_, 3, v___x_3979_);
lean_closure_set(v___y_3987_, 4, v___x_3980_);
lean_closure_set(v___y_3987_, 5, v___x_3981_);
v___x_3988_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withSimpDiagnostics___boxed), 10, 1);
lean_closure_set(v___x_3988_, 0, v___y_3987_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___x_3988_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_, v_a_3976_, v_a_3977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_evalDSimpTrace___boxed(lean_object* v_stx_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_, lean_object* v_a_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_, lean_object* v_a_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_){
_start:
{
lean_object* v_res_4001_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalDSimpTrace(v_stx_3991_, v_a_3992_, v_a_3993_, v_a_3994_, v_a_3995_, v_a_3996_, v_a_3997_, v_a_3998_, v_a_3999_);
v_res_4001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4001_, 0, _res.v0);
}
lean_dec(v_a_3999_);
lean_dec_ref(v_a_3998_);
lean_dec(v_a_3997_);
lean_dec_ref(v_a_3996_);
lean_dec(v_a_3995_);
lean_dec_ref(v_a_3994_);
lean_dec(v_a_3993_);
lean_dec_ref(v_a_3992_);
return v_res_4001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1(){
_start:
{
lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; 
v___x_4009_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_4010_ = ((lean_object*)(l_Lean_Elab_Tactic_evalDSimpTrace___closed__1));
v___x_4011_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1));
v___x_4012_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalDSimpTrace___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4009_, v___x_4010_, v___x_4011_, v___x_4012_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___boxed(lean_object* v_a_4015_){
_start:
{
lean_object* v_res_4016_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1();
v_res_4016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4016_, 0, _res.v0);
}
return v_res_4016_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3(){
_start:
{
lean_object* v___x_4043_; lean_object* v___x_4044_; 
v___x_4043_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___closed__1));
v___x_4044_ = ((lean_object*)(l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_4043_, v___x_4044_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___boxed(lean_object* v_a_4047_){
_start:
{
lean_object* v_res_4048_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3();
v_res_4048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4048_, 0, _res.v0);
}
return v_res_4048_;
}
}
lean_object* runtime_initialize_Lean_Elab_ElabRules(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_LibrarySuggestions_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_SimpTrace(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_ElabRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_LibrarySuggestions_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpTrace___regBuiltin_Lean_Elab_Tactic_evalSimpTrace_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalSimpAllTrace___regBuiltin_Lean_Elab_Tactic_evalSimpAllTrace_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_SimpTrace_0__Lean_Elab_Tactic_evalDSimpTrace___regBuiltin_Lean_Elab_Tactic_evalDSimpTrace_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_SimpTrace(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_ElabRules(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* initialize_Lean_LibrarySuggestions_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_SimpTrace(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_ElabRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_LibrarySuggestions_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_SimpTrace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_SimpTrace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_SimpTrace(builtin);
}
#ifdef __cplusplus
}
#endif
