// Lean compiler output
// Module: Lean.PostprocessTraces.PostprocessTracesCommand
// Imports: public meta import Lean.PostprocessTraces.Basic public meta import Lean.Elab.Command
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
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_stringToMessageData(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Elab_PostprocessTraces_postprocessMessage___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftCoreM___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Elab_isAbortExceptionId(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_PostprocessTraces_runAndCollectMessages(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Elab_PostprocessTraces_evalPostprocessorTopLevel(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__0 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__0_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "PostprocessTraces"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__1 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__1_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "postprocessTracesCmd"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__2 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__2_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value_aux_0),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(169, 31, 168, 57, 105, 170, 97, 138)}};
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value_aux_1),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(174, 16, 235, 102, 51, 61, 86, 237)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__4 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__4_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__4_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "postprocess_traces "};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__6 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__6_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__6_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__7 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__7_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__8 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__8_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__8_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__9 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__9_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__10 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__10_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__7_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__10_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__11 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__11_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " in"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__12 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__12_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__12_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__13 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__13_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__11_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__13_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__14 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__14_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ppLine"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__15 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__15_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__15_value),LEAN_SCALAR_PTR_LITERAL(117, 61, 38, 245, 158, 59, 171, 58)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__16 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__16_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__16_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__17 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__17_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__14_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__17_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__18 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__18_value;
static const lean_string_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__19 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__19_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__19_value),LEAN_SCALAR_PTR_LITERAL(29, 69, 134, 125, 237, 175, 69, 70)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__20 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__20_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__20_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__21 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__21_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__5_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__18_value),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__21_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__22 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__22_value;
static const lean_ctor_object l_Lean_PostprocessTraces_postprocessTracesCmd___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__22_value)}};
static const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd___closed__23 = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__23_value;
LEAN_EXPORT const lean_object* l_Lean_PostprocessTraces_postprocessTracesCmd = (const lean_object*)&l_Lean_PostprocessTraces_postprocessTracesCmd___closed__23_value;
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2_spec__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception: "};
static const lean_object* l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__0 = (const lean_object*)&l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___closed__0 = (const lean_object*)&l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PostprocessTraces_elabPostprocessTraces(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_55_ = lean_box(0);
v___x_56_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_57_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_56_);
lean_ctor_set(v___x_57_, 1, v___x_55_);
return v___x_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg(){
_start:
{
lean_object* v___x_59_; uint8_t v_tag_60_; 
v___x_59_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___closed__0);
v_tag_60_ = 1;
struct lean_results_1 _res = {v___x_59_, v_tag_60_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg___boxed(lean_object* v___y_61_){
_start:
{
lean_object* v_res_62_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg();
v_res_62_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_62_, 0, _res.v0);
}
return v_res_62_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0(lean_object* v_00_u03b1_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___boxed(lean_object* v_00_u03b1_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0(v_00_u03b1_69_, v___y_70_, v___y_71_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v___y_71_);
lean_dec_ref(v___y_70_);
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___lam__0(lean_object* v_roots_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
uint8_t v_tag_78_; 
v_tag_78_ = 0;
struct lean_results_1 _res = {v_roots_74_, v_tag_78_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___lam__0___boxed(lean_object* v_roots_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___lam__0(v_roots_79_, v___y_80_, v___y_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
return v_res_83_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_84_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__0);
v___x_86_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_86_, 0, v___x_85_);
return v___x_86_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_87_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1);
v___x_88_ = lean_unsigned_to_nat(0u);
v___x_89_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v___x_88_);
lean_ctor_set(v___x_89_, 2, v___x_88_);
lean_ctor_set(v___x_89_, 3, v___x_88_);
lean_ctor_set(v___x_89_, 4, v___x_87_);
lean_ctor_set(v___x_89_, 5, v___x_87_);
lean_ctor_set(v___x_89_, 6, v___x_87_);
lean_ctor_set(v___x_89_, 7, v___x_87_);
lean_ctor_set(v___x_89_, 8, v___x_87_);
lean_ctor_set(v___x_89_, 9, v___x_87_);
lean_ctor_set(v___x_89_, 10, v___x_87_);
return v___x_89_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_unsigned_to_nat(32u);
v___x_91_ = lean_mk_empty_array_with_capacity(v___x_90_);
v___x_92_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_92_, 0, v___x_91_);
return v___x_92_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_93_ = ((size_t)5ULL);
v___x_94_ = lean_unsigned_to_nat(0u);
v___x_95_ = lean_unsigned_to_nat(32u);
v___x_96_ = lean_mk_empty_array_with_capacity(v___x_95_);
v___x_97_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_98_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_96_);
lean_ctor_set(v___x_98_, 2, v___x_94_);
lean_ctor_set(v___x_98_, 3, v___x_94_);
lean_ctor_set_usize(v___x_98_, 4, v___x_93_);
return v___x_98_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_99_ = lean_box(1);
v___x_100_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__4);
v___x_101_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__1);
v___x_102_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
lean_ctor_set(v___x_102_, 1, v___x_100_);
lean_ctor_set(v___x_102_, 2, v___x_99_);
return v___x_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_msgData_103_, lean_object* v___y_104_){
_start:
{
lean_object* v___x_106_; lean_object* v_env_107_; uint8_t v___x_108_; lean_object* v_env_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v_scopes_112_; lean_object* v___x_113_; lean_object* v_opts_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v_tag_119_; 
v___x_106_ = lean_st_ref_get(v___y_104_);
v_env_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc_ref(v_env_107_);
lean_dec(v___x_106_);
v___x_108_ = 0;
v_env_109_ = l_Lean_Environment_setRecordingDeps(v_env_107_, v___x_108_);
v___x_110_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_111_ = lean_st_ref_get(v___y_104_);
v_scopes_112_ = lean_ctor_get(v___x_111_, 2);
lean_inc(v_scopes_112_);
lean_dec(v___x_111_);
v___x_113_ = l_List_head_x21___redArg(v___x_110_, v_scopes_112_);
lean_dec(v_scopes_112_);
v_opts_114_ = lean_ctor_get(v___x_113_, 1);
lean_inc_ref(v_opts_114_);
lean_dec(v___x_113_);
v___x_115_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__2);
v___x_116_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___closed__5);
v___x_117_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_117_, 0, v_env_109_);
lean_ctor_set(v___x_117_, 1, v___x_115_);
lean_ctor_set(v___x_117_, 2, v___x_116_);
lean_ctor_set(v___x_117_, 3, v_opts_114_);
v___x_118_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v_msgData_103_);
v_tag_119_ = 0;
struct lean_results_1 _res = {v___x_118_, v_tag_119_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_msgData_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg(v_msgData_120_, v___y_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v___y_121_);
return v_res_123_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0(uint8_t v_suppressElabErrors_125_, lean_object* v_x_126_){
_start:
{
if (lean_obj_tag(v_x_126_) == 1)
{
lean_object* v_pre_127_; 
v_pre_127_ = lean_ctor_get(v_x_126_, 0);
if (lean_obj_tag(v_pre_127_) == 0)
{
lean_object* v_str_128_; lean_object* v___x_129_; uint8_t v___x_130_; 
v_str_128_ = lean_ctor_get(v_x_126_, 1);
v___x_129_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___closed__0));
v___x_130_ = lean_string_dec_eq(v_str_128_, v___x_129_);
if (v___x_130_ == 0)
{
return v___x_130_;
}
else
{
return v_suppressElabErrors_125_;
}
}
else
{
uint8_t v___x_131_; 
v___x_131_ = 0;
return v___x_131_;
}
}
else
{
uint8_t v___x_132_; 
v___x_132_ = 0;
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___boxed(lean_object* v_suppressElabErrors_133_, lean_object* v_x_134_){
_start:
{
uint8_t v_suppressElabErrors_boxed_135_; uint8_t v_res_136_; lean_object* v_r_137_; 
v_suppressElabErrors_boxed_135_ = lean_unbox(v_suppressElabErrors_133_);
v_res_136_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0(v_suppressElabErrors_boxed_135_, v_x_134_);
lean_dec(v_x_134_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__5(lean_object* v_opts_138_, lean_object* v_opt_139_){
_start:
{
lean_object* v_name_140_; lean_object* v_defValue_141_; lean_object* v_map_142_; lean_object* v___x_143_; 
v_name_140_ = lean_ctor_get(v_opt_139_, 0);
v_defValue_141_ = lean_ctor_get(v_opt_139_, 1);
v_map_142_ = lean_ctor_get(v_opts_138_, 0);
v___x_143_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_142_, v_name_140_);
if (!lean_is_scalar(v___x_143_))
{
lean_object* v_val_145_; 
v_val_145_ = lean_ctor_get(v___x_143_, 0);
lean_inc(v_val_145_);
lean_dec_ref_known(v___x_143_, 1);
if (lean_obj_tag(v_val_145_) == 1)
{
uint8_t v_v_146_; 
v_v_146_ = lean_ctor_get_uint8(v_val_145_, 0);
lean_dec_ref_known(v_val_145_, 0);
return v_v_146_;
}
else
{
uint8_t v___x_147_; 
lean_dec(v_val_145_);
v___x_147_ = lean_unbox(v_defValue_141_);
return v___x_147_;
}
}
else
{
uint8_t v___x_144_; 
v___x_144_ = lean_unbox(v_defValue_141_);
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__5___boxed(lean_object* v_opts_148_, lean_object* v_opt_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__5(v_opts_148_, v_opt_149_);
lean_dec_ref(v_opt_149_);
lean_dec_ref(v_opts_148_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2(lean_object* v_ref_153_, lean_object* v_msgData_154_, uint8_t v_severity_155_, uint8_t v_isSilent_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
uint8_t v___y_161_; lean_object* v___y_162_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; uint8_t v___y_167_; lean_object* v___y_168_; uint8_t v___y_206_; lean_object* v___y_207_; uint8_t v___y_208_; lean_object* v___y_209_; uint8_t v___y_226_; uint8_t v___y_227_; lean_object* v___y_228_; lean_object* v___y_229_; uint8_t v___y_233_; uint8_t v___y_234_; uint8_t v___x_242_; uint8_t v___y_244_; uint8_t v___x_254_; 
v___x_242_ = 2;
v___x_254_ = l_Lean_instBEqMessageSeverity_beq(v_severity_155_, v___x_242_);
if (v___x_254_ == 0)
{
v___y_244_ = v___x_254_;
goto v___jp_243_;
}
else
{
uint8_t v___x_255_; 
lean_inc_ref(v_msgData_154_);
v___x_255_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_154_);
if (v___x_255_ == 0)
{
v___y_244_ = v___x_255_;
goto v___jp_243_;
}
else
{
lean_object* v___x_256_; uint8_t v_tag_257_; 
lean_dec_ref(v_msgData_154_);
v___x_256_ = lean_box(0);
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
}
v___jp_160_:
{
lean_object* v___y_169_; uint8_t v___y_170_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_168_);
v___y_169_ = _res.v0;
v___y_170_ = _res.v1;
}
if (v___y_170_ == 0)
{
lean_object* v_currNamespace_171_; lean_object* v___y_172_; uint8_t v___y_173_; 
v_currNamespace_171_ = lean_ctor_get(v___y_169_, 2);
lean_inc(v_currNamespace_171_);
lean_dec(v___y_169_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_168_);
v___y_172_ = _res.v0;
v___y_173_ = _res.v1;
}
if (v___y_173_ == 0)
{
lean_object* v_openDecls_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v_env_179_; lean_object* v_messages_180_; lean_object* v_scopes_181_; lean_object* v_usedQuotCtxts_182_; lean_object* v_nextMacroScope_183_; lean_object* v_maxRecDepth_184_; lean_object* v_ngen_185_; lean_object* v_auxDeclNGen_186_; lean_object* v_infoState_187_; lean_object* v_traceState_188_; lean_object* v_snapshotTasks_189_; lean_object* v_prevLinterStates_190_; lean_object* v_codeQualityEntryTasks_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_202_; 
v_openDecls_174_ = lean_ctor_get(v___y_172_, 3);
lean_inc(v_openDecls_174_);
lean_dec(v___y_172_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v_currNamespace_171_);
lean_ctor_set(v___x_175_, 1, v_openDecls_174_);
v___x_176_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
lean_ctor_set(v___x_176_, 1, v___y_166_);
lean_inc_ref(v___y_164_);
lean_inc_ref(v___y_165_);
v___x_177_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_177_, 0, v___y_165_);
lean_ctor_set(v___x_177_, 1, v___y_163_);
lean_ctor_set(v___x_177_, 2, v___y_162_);
lean_ctor_set(v___x_177_, 3, v___y_164_);
lean_ctor_set(v___x_177_, 4, v___x_176_);
lean_ctor_set_uint8(v___x_177_, sizeof(void*)*5, v___y_161_);
lean_ctor_set_uint8(v___x_177_, sizeof(void*)*5 + 1, v___y_167_);
lean_ctor_set_uint8(v___x_177_, sizeof(void*)*5 + 2, v_isSilent_156_);
v___x_178_ = lean_st_ref_take(v___y_168_);
v_env_179_ = lean_ctor_get(v___x_178_, 0);
v_messages_180_ = lean_ctor_get(v___x_178_, 1);
v_scopes_181_ = lean_ctor_get(v___x_178_, 2);
v_usedQuotCtxts_182_ = lean_ctor_get(v___x_178_, 3);
v_nextMacroScope_183_ = lean_ctor_get(v___x_178_, 4);
v_maxRecDepth_184_ = lean_ctor_get(v___x_178_, 5);
v_ngen_185_ = lean_ctor_get(v___x_178_, 6);
v_auxDeclNGen_186_ = lean_ctor_get(v___x_178_, 7);
v_infoState_187_ = lean_ctor_get(v___x_178_, 8);
v_traceState_188_ = lean_ctor_get(v___x_178_, 9);
v_snapshotTasks_189_ = lean_ctor_get(v___x_178_, 10);
v_prevLinterStates_190_ = lean_ctor_get(v___x_178_, 11);
v_codeQualityEntryTasks_191_ = lean_ctor_get(v___x_178_, 12);
v_isSharedCheck_202_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_202_ == 0)
{
v___x_193_ = v___x_178_;
v_isShared_194_ = v_isSharedCheck_202_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_codeQualityEntryTasks_191_);
lean_inc(v_prevLinterStates_190_);
lean_inc(v_snapshotTasks_189_);
lean_inc(v_traceState_188_);
lean_inc(v_infoState_187_);
lean_inc(v_auxDeclNGen_186_);
lean_inc(v_ngen_185_);
lean_inc(v_maxRecDepth_184_);
lean_inc(v_nextMacroScope_183_);
lean_inc(v_usedQuotCtxts_182_);
lean_inc(v_scopes_181_);
lean_inc(v_messages_180_);
lean_inc(v_env_179_);
lean_dec(v___x_178_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_202_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_198_; 
v___x_195_ = lean_box(0);
v___x_196_ = l_Lean_MessageLog_add(v___x_177_, v_messages_180_);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 1, v___x_196_);
v___x_198_ = v___x_193_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_env_179_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_201_, 2, v_scopes_181_);
lean_ctor_set(v_reuseFailAlloc_201_, 3, v_usedQuotCtxts_182_);
lean_ctor_set(v_reuseFailAlloc_201_, 4, v_nextMacroScope_183_);
lean_ctor_set(v_reuseFailAlloc_201_, 5, v_maxRecDepth_184_);
lean_ctor_set(v_reuseFailAlloc_201_, 6, v_ngen_185_);
lean_ctor_set(v_reuseFailAlloc_201_, 7, v_auxDeclNGen_186_);
lean_ctor_set(v_reuseFailAlloc_201_, 8, v_infoState_187_);
lean_ctor_set(v_reuseFailAlloc_201_, 9, v_traceState_188_);
lean_ctor_set(v_reuseFailAlloc_201_, 10, v_snapshotTasks_189_);
lean_ctor_set(v_reuseFailAlloc_201_, 11, v_prevLinterStates_190_);
lean_ctor_set(v_reuseFailAlloc_201_, 12, v_codeQualityEntryTasks_191_);
v___x_198_ = v_reuseFailAlloc_201_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_199_; uint8_t v_tag_200_; 
v___x_199_ = lean_st_ref_put(v___y_168_, v___x_198_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_195_, v_tag_200_};
return _res;
}
}
}
else
{
uint8_t v_tag_203_; 
lean_dec(v_currNamespace_171_);
lean_dec_ref(v___y_166_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___y_172_, v_tag_203_};
return _res;
}
}
else
{
uint8_t v_tag_204_; 
lean_dec_ref(v___y_166_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
v_tag_204_ = 1;
struct lean_results_1 _res = {v___y_169_, v_tag_204_};
return _res;
}
}
v___jp_205_:
{
lean_object* v_fileName_210_; lean_object* v_fileMap_211_; uint8_t v_suppressElabErrors_212_; lean_object* v___x_213_; lean_object* v___f_214_; lean_object* v___x_215_; lean_object* v___y_216_; uint8_t v___y_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v_fileName_210_ = lean_ctor_get(v___y_157_, 0);
v_fileMap_211_ = lean_ctor_get(v___y_157_, 1);
v_suppressElabErrors_212_ = lean_ctor_get_uint8(v___y_157_, sizeof(void*)*10);
v___x_213_ = lean_box(v_suppressElabErrors_212_);
v___f_214_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_214_, 0, v___x_213_);
v___x_215_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_154_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg(v___x_215_, v___y_158_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_211_, 2);
v___x_218_ = l_Lean_FileMap_toPosition(v_fileMap_211_, v___y_207_);
lean_dec(v___y_207_);
v___x_219_ = l_Lean_FileMap_toPosition(v_fileMap_211_, v___y_209_);
lean_dec(v___y_209_);
v___x_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
v___x_221_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___closed__0));
if (v_suppressElabErrors_212_ == 0)
{
lean_dec_ref(v___f_214_);
v___y_161_ = v___y_206_;
v___y_162_ = v___x_220_;
v___y_163_ = v___x_218_;
v___y_164_ = v___x_221_;
v___y_165_ = v_fileName_210_;
v___y_166_ = v___y_216_;
v___y_167_ = v___y_208_;
v___y_168_ = v___y_158_;
goto v___jp_160_;
}
else
{
uint8_t v___x_222_; 
lean_inc(v___y_216_);
v___x_222_ = l_Lean_MessageData_hasTag(v___f_214_, v___y_216_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; uint8_t v_tag_224_; 
lean_dec_ref_known(v___x_220_, 1);
lean_dec_ref(v___x_218_);
lean_dec(v___y_216_);
v___x_223_ = lean_box(0);
v_tag_224_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_224_};
return _res;
}
else
{
v___y_161_ = v___y_206_;
v___y_162_ = v___x_220_;
v___y_163_ = v___x_218_;
v___y_164_ = v___x_221_;
v___y_165_ = v_fileName_210_;
v___y_166_ = v___y_216_;
v___y_167_ = v___y_208_;
v___y_168_ = v___y_158_;
goto v___jp_160_;
}
}
}
v___jp_225_:
{
lean_object* v___x_230_; 
v___x_230_ = l_Lean_Syntax_getTailPos_x3f(v___y_228_, v___y_226_);
lean_dec(v___y_228_);
if (!lean_is_scalar(v___x_230_))
{
lean_object* v_val_231_; 
v_val_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_val_231_);
lean_dec_ref_known(v___x_230_, 1);
v___y_206_ = v___y_226_;
v___y_207_ = v___y_229_;
v___y_208_ = v___y_227_;
v___y_209_ = v_val_231_;
goto v___jp_205_;
}
else
{
lean_inc(v___y_229_);
v___y_206_ = v___y_226_;
v___y_207_ = v___y_229_;
v___y_208_ = v___y_227_;
v___y_209_ = v___y_229_;
goto v___jp_205_;
}
}
v___jp_232_:
{
lean_object* v___y_235_; uint8_t v___y_236_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_157_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
if (v___y_236_ == 0)
{
lean_object* v_ref_237_; lean_object* v___x_238_; 
v_ref_237_ = l_Lean_replaceRef(v_ref_153_, v___y_235_);
lean_dec(v___y_235_);
v___x_238_ = l_Lean_Syntax_getPos_x3f(v_ref_237_, v___y_233_);
if (!lean_is_scalar(v___x_238_))
{
lean_object* v_val_240_; 
v_val_240_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_val_240_);
lean_dec_ref_known(v___x_238_, 1);
v___y_226_ = v___y_233_;
v___y_227_ = v___y_234_;
v___y_228_ = v_ref_237_;
v___y_229_ = v_val_240_;
goto v___jp_225_;
}
else
{
lean_object* v___x_239_; 
v___x_239_ = lean_unsigned_to_nat(0u);
v___y_226_ = v___y_233_;
v___y_227_ = v___y_234_;
v___y_228_ = v_ref_237_;
v___y_229_ = v___x_239_;
goto v___jp_225_;
}
}
else
{
uint8_t v_tag_241_; 
lean_dec_ref(v_msgData_154_);
v_tag_241_ = 1;
struct lean_results_1 _res = {v___y_235_, v_tag_241_};
return _res;
}
}
v___jp_243_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v_scopes_247_; lean_object* v___x_248_; lean_object* v_opts_249_; uint8_t v___x_250_; uint8_t v___x_251_; 
v___x_245_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_246_ = lean_st_ref_get(v___y_158_);
v_scopes_247_ = lean_ctor_get(v___x_246_, 2);
lean_inc(v_scopes_247_);
lean_dec(v___x_246_);
v___x_248_ = l_List_head_x21___redArg(v___x_245_, v_scopes_247_);
lean_dec(v_scopes_247_);
v_opts_249_ = lean_ctor_get(v___x_248_, 1);
lean_inc_ref(v_opts_249_);
lean_dec(v___x_248_);
v___x_250_ = 1;
v___x_251_ = l_Lean_instBEqMessageSeverity_beq(v_severity_155_, v___x_250_);
if (v___x_251_ == 0)
{
lean_dec_ref(v_opts_249_);
v___y_233_ = v___y_244_;
v___y_234_ = v_severity_155_;
goto v___jp_232_;
}
else
{
lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_252_ = l_Lean_warningAsError;
v___x_253_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__5(v_opts_249_, v___x_252_);
lean_dec_ref(v_opts_249_);
if (v___x_253_ == 0)
{
v___y_233_ = v___y_244_;
v___y_234_ = v_severity_155_;
goto v___jp_232_;
}
else
{
v___y_233_ = v___y_244_;
v___y_234_ = v___x_242_;
goto v___jp_232_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2___boxed(lean_object* v_ref_258_, lean_object* v_msgData_259_, lean_object* v_severity_260_, lean_object* v_isSilent_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
uint8_t v_severity_boxed_265_; uint8_t v_isSilent_boxed_266_; lean_object* v_res_267_; 
v_severity_boxed_265_ = lean_unbox(v_severity_260_);
v_isSilent_boxed_266_ = lean_unbox(v_isSilent_261_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2(v_ref_258_, v_msgData_259_, v_severity_boxed_265_, v_isSilent_boxed_266_, v___y_262_, v___y_263_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v_ref_258_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2_spec__4(lean_object* v_msgData_268_, uint8_t v_severity_269_, uint8_t v_isSilent_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
lean_object* v___y_274_; uint8_t v___y_275_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_271_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___y_276_; uint8_t v___y_277_; 
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2(v___y_274_, v_msgData_268_, v_severity_269_, v_isSilent_270_, v___y_271_, v___y_272_);
v___y_276_ = _res.v0;
v___y_277_ = _res.v1;
}
lean_dec(v___y_274_);
struct lean_results_1 _res = {v___y_276_, v___y_277_};
return _res;
}
else
{
uint8_t v_tag_278_; 
lean_dec_ref(v_msgData_268_);
v_tag_278_ = 1;
struct lean_results_1 _res = {v___y_274_, v_tag_278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2_spec__4___boxed(lean_object* v_msgData_279_, lean_object* v_severity_280_, lean_object* v_isSilent_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
uint8_t v_severity_boxed_285_; uint8_t v_isSilent_boxed_286_; lean_object* v_res_287_; 
v_severity_boxed_285_ = lean_unbox(v_severity_280_);
v_isSilent_boxed_286_ = lean_unbox(v_isSilent_281_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2_spec__4(v_msgData_279_, v_severity_boxed_285_, v_isSilent_boxed_286_, v___y_282_, v___y_283_);
v_res_287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_287_, 0, _res.v0);
}
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
return v_res_287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2(lean_object* v_msgData_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
uint8_t v___x_292_; uint8_t v___x_293_; 
v___x_292_ = 2;
v___x_293_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2_spec__4(v_msgData_288_, v___x_292_, v___x_293_, v___y_289_, v___y_290_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2___boxed(lean_object* v_msgData_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v_res_300_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2(v_msgData_296_, v___y_297_, v___y_298_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
return v_res_300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1(lean_object* v_ref_301_, lean_object* v_msgData_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
uint8_t v___x_306_; uint8_t v___x_307_; 
v___x_306_ = 2;
v___x_307_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2(v_ref_301_, v_msgData_302_, v___x_306_, v___x_307_, v___y_303_, v___y_304_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1___boxed(lean_object* v_ref_310_, lean_object* v_msgData_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1(v_ref_310_, v_msgData_311_, v___y_312_, v___y_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v_ref_310_);
return v_res_315_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__1(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__0));
v___x_318_ = l_Lean_stringToMessageData(v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(lean_object* v_ex_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
if (lean_ptr_tag(v_ex_319_) == 0)
{
lean_object* v_ref_326_; lean_object* v_msg_327_; lean_object* v___y_328_; uint8_t v___y_329_; 
v_ref_326_ = lean_ctor_get(v_ex_319_, 0);
lean_inc(v_ref_326_);
v_msg_327_ = lean_ctor_get(v_ex_319_, 1);
lean_inc_ref(v_msg_327_);
lean_dec_ref_known(v_ex_319_, 2);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1(v_ref_326_, v_msg_327_, v___y_320_, v___y_321_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
lean_dec(v_ref_326_);
struct lean_results_1 _res = {v___y_328_, v___y_329_};
return _res;
}
else
{
lean_object* v_id_330_; uint8_t v___x_331_; 
v_id_330_ = lean_ctor_get(v_ex_319_, 0);
lean_inc(v_id_330_);
v___x_331_ = l_Lean_Elab_isAbortExceptionId(v_id_330_);
if (v___x_331_ == 0)
{
uint8_t v___x_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_351_; 
v___x_332_ = l_Lean_Exception_isInterrupt(v_ex_319_);
v_isSharedCheck_351_ = !lean_is_exclusive(v_ex_319_);
if (v_isSharedCheck_351_ == 0)
{
lean_object* v_unused_352_; lean_object* v_unused_353_; 
v_unused_352_ = lean_ctor_get(v_ex_319_, 1);
lean_dec(v_unused_352_);
v_unused_353_ = lean_ctor_get(v_ex_319_, 0);
lean_dec(v_unused_353_);
v___x_334_ = v_ex_319_;
v_isShared_335_ = v_isSharedCheck_351_;
goto v_resetjp_333_;
}
else
{
lean_dec(v_ex_319_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_351_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
if (v___x_332_ == 0)
{
lean_object* v___y_336_; uint8_t v___y_337_; 
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_330_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
lean_dec(v_id_330_);
if (v___y_337_ == 0)
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
lean_del_object(v___x_334_);
v___x_338_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___closed__1);
v___x_339_ = l_Lean_MessageData_ofName(v___y_336_);
v___x_340_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_340_, 0, v___x_338_);
lean_ctor_set(v___x_340_, 1, v___x_339_);
return l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__2(v___x_340_, v___y_320_, v___y_321_);
}
else
{
lean_object* v_ref_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_348_; 
v_ref_343_ = lean_ctor_get(v___y_320_, 7);
v___x_344_ = lean_io_error_to_string(v___y_336_);
v___x_345_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
v___x_346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
lean_inc(v_ref_343_);
if (v_isShared_335_ == 0)
{
lean_ctor_set_tag(v___x_334_, 0);
lean_ctor_set(v___x_334_, 1, v___x_346_);
lean_ctor_set(v___x_334_, 0, v_ref_343_);
v___x_348_ = v___x_334_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_ref_343_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v___x_346_);
v___x_348_ = v_reuseFailAlloc_350_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
uint8_t v_tag_349_; 
v_tag_349_ = 1;
struct lean_results_1 _res = {v___x_348_, v_tag_349_};
return _res;
}
}
}
else
{
lean_del_object(v___x_334_);
lean_dec(v_id_330_);
goto v___jp_323_;
}
}
}
else
{
lean_dec(v_id_330_);
lean_dec_ref_known(v_ex_319_, 2);
goto v___jp_323_;
}
}
v___jp_323_:
{
lean_object* v___x_324_; uint8_t v_tag_325_; 
v___x_324_ = lean_box(0);
v_tag_325_ = 0;
struct lean_results_1 _res = {v___x_324_, v_tag_325_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1___boxed(lean_object* v_ex_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v_res_358_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(v_ex_354_, v___y_355_, v___y_356_);
v_res_358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_358_, 0, _res.v0);
}
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
return v_res_358_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__2(lean_object* v_a_359_, lean_object* v_as_360_, size_t v_sz_361_, size_t v_i_362_, lean_object* v_b_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v_a_368_; uint8_t v___x_373_; 
v___x_373_ = lean_usize_dec_lt(v_i_362_, v_sz_361_);
if (v___x_373_ == 0)
{
uint8_t v_tag_374_; 
lean_dec_ref(v_a_359_);
v_tag_374_ = 0;
struct lean_results_1 _res = {v_b_363_, v_tag_374_};
return _res;
}
else
{
lean_object* v___x_375_; lean_object* v_a_376_; lean_object* v___x_377_; lean_object* v___y_378_; uint8_t v___y_379_; 
v___x_375_ = lean_box(0);
v_a_376_ = lean_array_uget_borrowed(v_as_360_, v_i_362_);
lean_inc(v_a_376_);
lean_inc_ref(v_a_359_);
v___x_377_ = lean_alloc_closure((void*)(l_Lean_Elab_PostprocessTraces_postprocessMessage___boxed), 5, 2);
lean_closure_set(v___x_377_, 0, v_a_359_);
lean_closure_set(v___x_377_, 1, v_a_376_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftCoreM___redArg(v___x_377_, v___y_364_, v___y_365_);
v___y_378_ = _res.v0;
v___y_379_ = _res.v1;
}
if (v___y_379_ == 0)
{
if (lean_obj_tag(v___y_378_) == 1)
{
lean_object* v_val_380_; lean_object* v___x_381_; lean_object* v_env_382_; lean_object* v_messages_383_; lean_object* v_scopes_384_; lean_object* v_usedQuotCtxts_385_; lean_object* v_nextMacroScope_386_; lean_object* v_maxRecDepth_387_; lean_object* v_ngen_388_; lean_object* v_auxDeclNGen_389_; lean_object* v_infoState_390_; lean_object* v_traceState_391_; lean_object* v_snapshotTasks_392_; lean_object* v_prevLinterStates_393_; lean_object* v_codeQualityEntryTasks_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_403_; 
v_val_380_ = lean_ctor_get(v___y_378_, 0);
lean_inc(v_val_380_);
lean_dec_ref_known(v___y_378_, 1);
v___x_381_ = lean_st_ref_take(v___y_365_);
v_env_382_ = lean_ctor_get(v___x_381_, 0);
v_messages_383_ = lean_ctor_get(v___x_381_, 1);
v_scopes_384_ = lean_ctor_get(v___x_381_, 2);
v_usedQuotCtxts_385_ = lean_ctor_get(v___x_381_, 3);
v_nextMacroScope_386_ = lean_ctor_get(v___x_381_, 4);
v_maxRecDepth_387_ = lean_ctor_get(v___x_381_, 5);
v_ngen_388_ = lean_ctor_get(v___x_381_, 6);
v_auxDeclNGen_389_ = lean_ctor_get(v___x_381_, 7);
v_infoState_390_ = lean_ctor_get(v___x_381_, 8);
v_traceState_391_ = lean_ctor_get(v___x_381_, 9);
v_snapshotTasks_392_ = lean_ctor_get(v___x_381_, 10);
v_prevLinterStates_393_ = lean_ctor_get(v___x_381_, 11);
v_codeQualityEntryTasks_394_ = lean_ctor_get(v___x_381_, 12);
v_isSharedCheck_403_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_403_ == 0)
{
v___x_396_ = v___x_381_;
v_isShared_397_ = v_isSharedCheck_403_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_codeQualityEntryTasks_394_);
lean_inc(v_prevLinterStates_393_);
lean_inc(v_snapshotTasks_392_);
lean_inc(v_traceState_391_);
lean_inc(v_infoState_390_);
lean_inc(v_auxDeclNGen_389_);
lean_inc(v_ngen_388_);
lean_inc(v_maxRecDepth_387_);
lean_inc(v_nextMacroScope_386_);
lean_inc(v_usedQuotCtxts_385_);
lean_inc(v_scopes_384_);
lean_inc(v_messages_383_);
lean_inc(v_env_382_);
lean_dec(v___x_381_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_403_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v___x_398_; lean_object* v___x_400_; 
v___x_398_ = l_Lean_MessageLog_add(v_val_380_, v_messages_383_);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 1, v___x_398_);
v___x_400_ = v___x_396_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_env_382_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v_scopes_384_);
lean_ctor_set(v_reuseFailAlloc_402_, 3, v_usedQuotCtxts_385_);
lean_ctor_set(v_reuseFailAlloc_402_, 4, v_nextMacroScope_386_);
lean_ctor_set(v_reuseFailAlloc_402_, 5, v_maxRecDepth_387_);
lean_ctor_set(v_reuseFailAlloc_402_, 6, v_ngen_388_);
lean_ctor_set(v_reuseFailAlloc_402_, 7, v_auxDeclNGen_389_);
lean_ctor_set(v_reuseFailAlloc_402_, 8, v_infoState_390_);
lean_ctor_set(v_reuseFailAlloc_402_, 9, v_traceState_391_);
lean_ctor_set(v_reuseFailAlloc_402_, 10, v_snapshotTasks_392_);
lean_ctor_set(v_reuseFailAlloc_402_, 11, v_prevLinterStates_393_);
lean_ctor_set(v_reuseFailAlloc_402_, 12, v_codeQualityEntryTasks_394_);
v___x_400_ = v_reuseFailAlloc_402_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_401_; 
v___x_401_ = lean_st_ref_put(v___y_365_, v___x_400_);
v_a_368_ = v___x_375_;
goto v___jp_367_;
}
}
}
else
{
lean_dec(v___y_378_);
v_a_368_ = v___x_375_;
goto v___jp_367_;
}
}
else
{
uint8_t v___x_404_; 
v___x_404_ = l_Lean_Exception_isInterrupt(v___y_378_);
if (v___x_404_ == 0)
{
lean_object* v___y_405_; uint8_t v___y_406_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(v___y_378_, v___y_364_, v___y_365_);
v___y_405_ = _res.v0;
v___y_406_ = _res.v1;
}
if (v___y_406_ == 0)
{
lean_object* v___x_407_; lean_object* v_env_408_; lean_object* v_messages_409_; lean_object* v_scopes_410_; lean_object* v_usedQuotCtxts_411_; lean_object* v_nextMacroScope_412_; lean_object* v_maxRecDepth_413_; lean_object* v_ngen_414_; lean_object* v_auxDeclNGen_415_; lean_object* v_infoState_416_; lean_object* v_traceState_417_; lean_object* v_snapshotTasks_418_; lean_object* v_prevLinterStates_419_; lean_object* v_codeQualityEntryTasks_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_429_; 
lean_dec(v___y_405_);
v___x_407_ = lean_st_ref_take(v___y_365_);
v_env_408_ = lean_ctor_get(v___x_407_, 0);
v_messages_409_ = lean_ctor_get(v___x_407_, 1);
v_scopes_410_ = lean_ctor_get(v___x_407_, 2);
v_usedQuotCtxts_411_ = lean_ctor_get(v___x_407_, 3);
v_nextMacroScope_412_ = lean_ctor_get(v___x_407_, 4);
v_maxRecDepth_413_ = lean_ctor_get(v___x_407_, 5);
v_ngen_414_ = lean_ctor_get(v___x_407_, 6);
v_auxDeclNGen_415_ = lean_ctor_get(v___x_407_, 7);
v_infoState_416_ = lean_ctor_get(v___x_407_, 8);
v_traceState_417_ = lean_ctor_get(v___x_407_, 9);
v_snapshotTasks_418_ = lean_ctor_get(v___x_407_, 10);
v_prevLinterStates_419_ = lean_ctor_get(v___x_407_, 11);
v_codeQualityEntryTasks_420_ = lean_ctor_get(v___x_407_, 12);
v_isSharedCheck_429_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_429_ == 0)
{
v___x_422_ = v___x_407_;
v_isShared_423_ = v_isSharedCheck_429_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_codeQualityEntryTasks_420_);
lean_inc(v_prevLinterStates_419_);
lean_inc(v_snapshotTasks_418_);
lean_inc(v_traceState_417_);
lean_inc(v_infoState_416_);
lean_inc(v_auxDeclNGen_415_);
lean_inc(v_ngen_414_);
lean_inc(v_maxRecDepth_413_);
lean_inc(v_nextMacroScope_412_);
lean_inc(v_usedQuotCtxts_411_);
lean_inc(v_scopes_410_);
lean_inc(v_messages_409_);
lean_inc(v_env_408_);
lean_dec(v___x_407_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_429_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_424_; lean_object* v___x_426_; 
lean_inc(v_a_376_);
v___x_424_ = l_Lean_MessageLog_add(v_a_376_, v_messages_409_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 1, v___x_424_);
v___x_426_ = v___x_422_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v_env_408_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_428_, 2, v_scopes_410_);
lean_ctor_set(v_reuseFailAlloc_428_, 3, v_usedQuotCtxts_411_);
lean_ctor_set(v_reuseFailAlloc_428_, 4, v_nextMacroScope_412_);
lean_ctor_set(v_reuseFailAlloc_428_, 5, v_maxRecDepth_413_);
lean_ctor_set(v_reuseFailAlloc_428_, 6, v_ngen_414_);
lean_ctor_set(v_reuseFailAlloc_428_, 7, v_auxDeclNGen_415_);
lean_ctor_set(v_reuseFailAlloc_428_, 8, v_infoState_416_);
lean_ctor_set(v_reuseFailAlloc_428_, 9, v_traceState_417_);
lean_ctor_set(v_reuseFailAlloc_428_, 10, v_snapshotTasks_418_);
lean_ctor_set(v_reuseFailAlloc_428_, 11, v_prevLinterStates_419_);
lean_ctor_set(v_reuseFailAlloc_428_, 12, v_codeQualityEntryTasks_420_);
v___x_426_ = v_reuseFailAlloc_428_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_427_; 
v___x_427_ = lean_st_ref_put(v___y_365_, v___x_426_);
v_a_368_ = v___x_375_;
goto v___jp_367_;
}
}
}
else
{
lean_dec_ref(v_a_359_);
struct lean_results_1 _res = {v___y_405_, v___y_406_};
return _res;
}
}
else
{
uint8_t v_tag_430_; 
lean_dec_ref(v_a_359_);
v_tag_430_ = 1;
struct lean_results_1 _res = {v___y_378_, v_tag_430_};
return _res;
}
}
}
v___jp_367_:
{
size_t v___x_369_; size_t v___x_370_; 
v___x_369_ = ((size_t)1ULL);
v___x_370_ = lean_usize_add(v_i_362_, v___x_369_);
v_i_362_ = v___x_370_;
v_b_363_ = v_a_368_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__2___boxed(lean_object* v_a_431_, lean_object* v_as_432_, lean_object* v_sz_433_, lean_object* v_i_434_, lean_object* v_b_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
size_t v_sz_boxed_439_; size_t v_i_boxed_440_; lean_object* v_res_441_; 
v_sz_boxed_439_ = lean_unbox_usize(v_sz_433_);
lean_dec(v_sz_433_);
v_i_boxed_440_ = lean_unbox_usize(v_i_434_);
lean_dec(v_i_434_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__2(v_a_431_, v_as_432_, v_sz_boxed_439_, v_i_boxed_440_, v_b_435_, v___y_436_, v___y_437_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec_ref(v_as_432_);
return v_res_441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_PostprocessTraces_elabPostprocessTraces(lean_object* v_x_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = ((lean_object*)(l_Lean_PostprocessTraces_postprocessTracesCmd___closed__3));
lean_inc(v_x_443_);
v___x_448_ = l_Lean_Syntax_isOfKind(v_x_443_, v___x_447_);
if (v___x_448_ == 0)
{
lean_dec(v_x_443_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__0___redArg();
}
else
{
lean_object* v___f_451_; lean_object* v___x_452_; lean_object* v_post_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v_a_457_; lean_object* v___y_467_; uint8_t v___y_468_; 
v___f_451_ = ((lean_object*)(l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___closed__0));
v___x_452_ = lean_unsigned_to_nat(1u);
v_post_453_ = l_Lean_Syntax_getArg(v_x_443_, v___x_452_);
v___x_454_ = lean_unsigned_to_nat(3u);
v___x_455_ = l_Lean_Syntax_getArg(v_x_443_, v___x_454_);
lean_dec(v_x_443_);
{
struct lean_results_1 _res = l_Lean_Elab_PostprocessTraces_evalPostprocessorTopLevel(v_post_453_, v_a_444_, v_a_445_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
if (v___y_468_ == 0)
{
v_a_457_ = v___y_467_;
goto v___jp_456_;
}
else
{
uint8_t v___x_469_; 
v___x_469_ = l_Lean_Exception_isInterrupt(v___y_467_);
if (v___x_469_ == 0)
{
lean_object* v___y_470_; uint8_t v___y_471_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1(v___y_467_, v_a_444_, v_a_445_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
lean_dec(v___y_470_);
v_a_457_ = v___f_451_;
goto v___jp_456_;
}
else
{
lean_dec(v___x_455_);
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
else
{
uint8_t v_tag_472_; 
lean_dec(v___x_455_);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_467_, v_tag_472_};
return _res;
}
}
v___jp_456_:
{
lean_object* v___y_458_; uint8_t v___y_459_; 
{
struct lean_results_1 _res = l_Lean_Elab_PostprocessTraces_runAndCollectMessages(v___x_455_, v_a_444_, v_a_445_);
v___y_458_ = _res.v0;
v___y_459_ = _res.v1;
}
if (v___y_459_ == 0)
{
lean_object* v___x_460_; size_t v_sz_461_; size_t v___x_462_; lean_object* v___y_463_; uint8_t v___y_464_; 
v___x_460_ = lean_box(0);
v_sz_461_ = lean_array_size(v___y_458_);
v___x_462_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__2(v_a_457_, v___y_458_, v_sz_461_, v___x_462_, v___x_460_, v_a_444_, v_a_445_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
lean_dec(v___y_458_);
if (v___y_464_ == 0)
{
uint8_t v_tag_465_; 
lean_dec(v___y_463_);
v_tag_465_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_465_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_463_, v___y_464_};
return _res;
}
}
else
{
uint8_t v_tag_466_; 
lean_dec_ref(v_a_457_);
v_tag_466_ = 1;
struct lean_results_1 _res = {v___y_458_, v_tag_466_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PostprocessTraces_elabPostprocessTraces___boxed(lean_object* v_x_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l_Lean_Elab_PostprocessTraces_elabPostprocessTraces(v_x_473_, v_a_474_, v_a_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4(lean_object* v_msgData_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___redArg(v_msgData_478_, v___y_480_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_msgData_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_PostprocessTraces_elabPostprocessTraces_spec__1_spec__1_spec__2_spec__4(v_msgData_484_, v___y_485_, v___y_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
return v_res_488_;
}
}
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_PostprocessTraces_PostprocessTracesCommand(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_PostprocessTraces_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_PostprocessTraces_PostprocessTracesCommand(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_PostprocessTraces_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_PostprocessTraces_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_PostprocessTraces_PostprocessTracesCommand(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_PostprocessTraces_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PostprocessTraces_PostprocessTracesCommand(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_PostprocessTraces_PostprocessTracesCommand(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_PostprocessTraces_PostprocessTracesCommand(builtin);
}
#ifdef __cplusplus
}
#endif
