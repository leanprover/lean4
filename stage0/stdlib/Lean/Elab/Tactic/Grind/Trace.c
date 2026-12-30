// Lean compiler output
// Module: Lean.Elab.Tactic.Grind.Trace
// Imports: public import Lean.Elab.Tactic.Grind.Basic import Lean.Elab.Tactic.Grind.Config import Lean.Elab.Tactic.Grind.Param import Lean.Meta.Tactic.TryThis import Lean.Meta.Tactic.Grind.Finish import Lean.Meta.Tactic.Grind.CollectParams import Lean.Meta.Sym.Grind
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_Grind_liftGrindM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_byContra_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_internalizeAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_tactic_hygienic;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
extern lean_object* l_Lean_Elab_Tactic_Grind_grindTacElabAttribute;
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_Meta_Tactic_TryThis_instInhabitedSuggestion_default;
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_getPreservedParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_saveState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_mkFinish(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkFinishTactic(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_mkGrindNext___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_checkSeqAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Result_toErrorMessageData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_withParams___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_withConfigItems___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "symByContra"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__4_value),LEAN_SCALAR_PTR_LITERAL(250, 214, 28, 119, 209, 102, 217, 193)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "by_contra"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__6_value;
static const lean_array_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "symIntros"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(51, 175, 114, 140, 112, 61, 143, 32)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "intros"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__11_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__12_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__13;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Try these:"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "generated tactic cannot close the goal"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__3;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\nInitial goal\n"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__5;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSeq"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "finish\?"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(13, 105, 206, 35, 173, 234, 53, 204)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`finish\?` failed, but resulting goal is not available"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__3___boxed(lean_object**);
static const lean_closure_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_saveState___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "finishTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 104, 221, 59, 99, 114, 168, 144)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1_value;
static const lean_array_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__1_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__2_value),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__3_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__4_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value),LEAN_SCALAR_PTR_LITERAL(243, 88, 6, 248, 93, 59, 25, 68)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Trace"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__5_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(186, 27, 67, 52, 119, 51, 108, 2)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(91, 188, 82, 28, 141, 159, 228, 71)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__8_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 23, 221, 94, 250, 9, 160, 105)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__9_value),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 10, 68, 183, 25, 215, 244, 80)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__10_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(193, 13, 146, 144, 74, 183, 56, 70)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__11_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 20, 224, 46, 151, 65, 68, 31)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "evalFinishTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__12_value),((lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(30, 0, 151, 159, 220, 77, 241, 66)}};
static const lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg(lean_object* v_x_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
lean_object* v_ctx_11_; lean_object* v_config_12_; lean_object* v_toContext_13_; lean_object* v_sctx_14_; lean_object* v_methods_15_; lean_object* v_params_16_; uint8_t v_sym_17_; lean_object* v_simp_18_; lean_object* v_simpMethods_19_; lean_object* v_symSimpMethods_20_; lean_object* v_symDSimpMethods_21_; lean_object* v_identity_22_; lean_object* v_activeSolvers_23_; uint8_t v_filterFacts_24_; lean_object* v_relevantSymbols_25_; lean_object* v_anchorRefs_x3f_26_; uint8_t v_anchors_27_; uint8_t v_cheapCases_28_; uint8_t v_reportMVarIssue_29_; lean_object* v_splitSource_30_; lean_object* v_ematchDiagSource_31_; lean_object* v_symPrios_32_; lean_object* v_extensions_33_; uint8_t v_debug_34_; uint8_t v_ematchDiag_35_; uint8_t v_markInstances_36_; uint8_t v_lax_37_; uint8_t v_suggestions_38_; uint8_t v_locals_39_; lean_object* v_branches_40_; lean_object* v_splits_41_; lean_object* v_ematch_42_; lean_object* v_gen_43_; lean_object* v_genLocal_44_; lean_object* v_instances_45_; uint8_t v_matchEqs_46_; uint8_t v_splitMatch_47_; uint8_t v_splitIte_48_; uint8_t v_splitIndPred_49_; uint8_t v_splitImp_50_; uint8_t v_filterFacts_51_; lean_object* v_canonHeartbeats_52_; uint8_t v_ext_53_; uint8_t v_extAll_54_; lean_object* v_extInstances_55_; uint8_t v_etaStruct_56_; uint8_t v_funext_57_; uint8_t v_lookahead_58_; uint8_t v_verbose_59_; uint8_t v_clean_60_; uint8_t v_qlia_61_; uint8_t v_mbtc_62_; uint8_t v_zetaDelta_63_; uint8_t v_zeta_64_; uint8_t v_distrib_65_; lean_object* v_maxChar_66_; uint8_t v_ring_67_; lean_object* v_ringSteps_68_; lean_object* v_ringMaxDegree_69_; uint8_t v_linarith_70_; uint8_t v_lia_71_; lean_object* v_liaSteps_72_; lean_object* v_liaReorders_73_; lean_object* v_liaReorderCases_74_; uint8_t v_hom_75_; uint8_t v_ac_76_; lean_object* v_acSteps_77_; lean_object* v_exp_78_; uint8_t v_abstractProof_79_; uint8_t v_inj_80_; uint8_t v_order_81_; lean_object* v_min_82_; lean_object* v_detailed_83_; uint8_t v_useSorry_84_; uint8_t v_revert_85_; uint8_t v_funCC_86_; uint8_t v_reducible_87_; lean_object* v_maxSuggestions_88_; uint8_t v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v_ctx_11_ = lean_ctor_get(v_a_2_, 1);
v_config_12_ = lean_ctor_get(v_ctx_11_, 4);
v_toContext_13_ = lean_ctor_get(v_a_2_, 0);
v_sctx_14_ = lean_ctor_get(v_a_2_, 2);
v_methods_15_ = lean_ctor_get(v_a_2_, 3);
v_params_16_ = lean_ctor_get(v_a_2_, 4);
v_sym_17_ = lean_ctor_get_uint8(v_a_2_, sizeof(void*)*5);
v_simp_18_ = lean_ctor_get(v_ctx_11_, 0);
v_simpMethods_19_ = lean_ctor_get(v_ctx_11_, 1);
v_symSimpMethods_20_ = lean_ctor_get(v_ctx_11_, 2);
v_symDSimpMethods_21_ = lean_ctor_get(v_ctx_11_, 3);
v_identity_22_ = lean_ctor_get(v_ctx_11_, 5);
v_activeSolvers_23_ = lean_ctor_get(v_ctx_11_, 6);
v_filterFacts_24_ = lean_ctor_get_uint8(v_ctx_11_, sizeof(void*)*13);
v_relevantSymbols_25_ = lean_ctor_get(v_ctx_11_, 7);
v_anchorRefs_x3f_26_ = lean_ctor_get(v_ctx_11_, 8);
v_anchors_27_ = lean_ctor_get_uint8(v_ctx_11_, sizeof(void*)*13 + 1);
v_cheapCases_28_ = lean_ctor_get_uint8(v_ctx_11_, sizeof(void*)*13 + 2);
v_reportMVarIssue_29_ = lean_ctor_get_uint8(v_ctx_11_, sizeof(void*)*13 + 3);
v_splitSource_30_ = lean_ctor_get(v_ctx_11_, 9);
v_ematchDiagSource_31_ = lean_ctor_get(v_ctx_11_, 10);
v_symPrios_32_ = lean_ctor_get(v_ctx_11_, 11);
v_extensions_33_ = lean_ctor_get(v_ctx_11_, 12);
v_debug_34_ = lean_ctor_get_uint8(v_ctx_11_, sizeof(void*)*13 + 4);
v_ematchDiag_35_ = lean_ctor_get_uint8(v_ctx_11_, sizeof(void*)*13 + 5);
v_markInstances_36_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 1);
v_lax_37_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 2);
v_suggestions_38_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 3);
v_locals_39_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 4);
v_branches_40_ = lean_ctor_get(v_config_12_, 0);
v_splits_41_ = lean_ctor_get(v_config_12_, 1);
v_ematch_42_ = lean_ctor_get(v_config_12_, 2);
v_gen_43_ = lean_ctor_get(v_config_12_, 3);
v_genLocal_44_ = lean_ctor_get(v_config_12_, 4);
v_instances_45_ = lean_ctor_get(v_config_12_, 5);
v_matchEqs_46_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 5);
v_splitMatch_47_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 6);
v_splitIte_48_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 7);
v_splitIndPred_49_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 8);
v_splitImp_50_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 9);
v_filterFacts_51_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 10);
v_canonHeartbeats_52_ = lean_ctor_get(v_config_12_, 6);
v_ext_53_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 11);
v_extAll_54_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 12);
v_extInstances_55_ = lean_ctor_get(v_config_12_, 7);
v_etaStruct_56_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 13);
v_funext_57_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 14);
v_lookahead_58_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 15);
v_verbose_59_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 16);
v_clean_60_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 17);
v_qlia_61_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 18);
v_mbtc_62_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 19);
v_zetaDelta_63_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 20);
v_zeta_64_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 21);
v_distrib_65_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 22);
v_maxChar_66_ = lean_ctor_get(v_config_12_, 8);
v_ring_67_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 23);
v_ringSteps_68_ = lean_ctor_get(v_config_12_, 9);
v_ringMaxDegree_69_ = lean_ctor_get(v_config_12_, 10);
v_linarith_70_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 24);
v_lia_71_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 25);
v_liaSteps_72_ = lean_ctor_get(v_config_12_, 11);
v_liaReorders_73_ = lean_ctor_get(v_config_12_, 12);
v_liaReorderCases_74_ = lean_ctor_get(v_config_12_, 13);
v_hom_75_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 26);
v_ac_76_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 27);
v_acSteps_77_ = lean_ctor_get(v_config_12_, 14);
v_exp_78_ = lean_ctor_get(v_config_12_, 15);
v_abstractProof_79_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 28);
v_inj_80_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 29);
v_order_81_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 30);
v_min_82_ = lean_ctor_get(v_config_12_, 16);
v_detailed_83_ = lean_ctor_get(v_config_12_, 17);
v_useSorry_84_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 31);
v_revert_85_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 32);
v_funCC_86_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 33);
v_reducible_87_ = lean_ctor_get_uint8(v_config_12_, sizeof(void*)*19 + 34);
v_maxSuggestions_88_ = lean_ctor_get(v_config_12_, 18);
v___x_89_ = 1;
lean_inc(v_maxSuggestions_88_);
lean_inc(v_detailed_83_);
lean_inc(v_min_82_);
lean_inc(v_exp_78_);
lean_inc(v_acSteps_77_);
lean_inc(v_liaReorderCases_74_);
lean_inc(v_liaReorders_73_);
lean_inc(v_liaSteps_72_);
lean_inc(v_ringMaxDegree_69_);
lean_inc(v_ringSteps_68_);
lean_inc(v_maxChar_66_);
lean_inc(v_extInstances_55_);
lean_inc(v_canonHeartbeats_52_);
lean_inc(v_instances_45_);
lean_inc(v_genLocal_44_);
lean_inc(v_gen_43_);
lean_inc(v_ematch_42_);
lean_inc(v_splits_41_);
lean_inc(v_branches_40_);
v___x_90_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_90_, 0, v_branches_40_);
lean_ctor_set(v___x_90_, 1, v_splits_41_);
lean_ctor_set(v___x_90_, 2, v_ematch_42_);
lean_ctor_set(v___x_90_, 3, v_gen_43_);
lean_ctor_set(v___x_90_, 4, v_genLocal_44_);
lean_ctor_set(v___x_90_, 5, v_instances_45_);
lean_ctor_set(v___x_90_, 6, v_canonHeartbeats_52_);
lean_ctor_set(v___x_90_, 7, v_extInstances_55_);
lean_ctor_set(v___x_90_, 8, v_maxChar_66_);
lean_ctor_set(v___x_90_, 9, v_ringSteps_68_);
lean_ctor_set(v___x_90_, 10, v_ringMaxDegree_69_);
lean_ctor_set(v___x_90_, 11, v_liaSteps_72_);
lean_ctor_set(v___x_90_, 12, v_liaReorders_73_);
lean_ctor_set(v___x_90_, 13, v_liaReorderCases_74_);
lean_ctor_set(v___x_90_, 14, v_acSteps_77_);
lean_ctor_set(v___x_90_, 15, v_exp_78_);
lean_ctor_set(v___x_90_, 16, v_min_82_);
lean_ctor_set(v___x_90_, 17, v_detailed_83_);
lean_ctor_set(v___x_90_, 18, v_maxSuggestions_88_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19, v___x_89_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 1, v_markInstances_36_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 2, v_lax_37_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 3, v_suggestions_38_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 4, v_locals_39_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 5, v_matchEqs_46_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 6, v_splitMatch_47_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 7, v_splitIte_48_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 8, v_splitIndPred_49_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 9, v_splitImp_50_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 10, v_filterFacts_51_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 11, v_ext_53_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 12, v_extAll_54_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 13, v_etaStruct_56_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 14, v_funext_57_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 15, v_lookahead_58_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 16, v_verbose_59_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 17, v_clean_60_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 18, v_qlia_61_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 19, v_mbtc_62_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 20, v_zetaDelta_63_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 21, v_zeta_64_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 22, v_distrib_65_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 23, v_ring_67_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 24, v_linarith_70_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 25, v_lia_71_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 26, v_hom_75_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 27, v_ac_76_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 28, v_abstractProof_79_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 29, v_inj_80_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 30, v_order_81_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 31, v_useSorry_84_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 32, v_revert_85_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 33, v_funCC_86_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*19 + 34, v_reducible_87_);
lean_inc_ref(v_extensions_33_);
lean_inc_ref(v_symPrios_32_);
lean_inc(v_ematchDiagSource_31_);
lean_inc(v_splitSource_30_);
lean_inc(v_anchorRefs_x3f_26_);
lean_inc(v_relevantSymbols_25_);
lean_inc_ref(v_activeSolvers_23_);
lean_inc(v_identity_22_);
lean_inc_ref(v_symDSimpMethods_21_);
lean_inc_ref(v_symSimpMethods_20_);
lean_inc_ref(v_simpMethods_19_);
lean_inc_ref(v_simp_18_);
v___x_91_ = lean_alloc_ctor(0, 13, 6);
lean_ctor_set(v___x_91_, 0, v_simp_18_);
lean_ctor_set(v___x_91_, 1, v_simpMethods_19_);
lean_ctor_set(v___x_91_, 2, v_symSimpMethods_20_);
lean_ctor_set(v___x_91_, 3, v_symDSimpMethods_21_);
lean_ctor_set(v___x_91_, 4, v___x_90_);
lean_ctor_set(v___x_91_, 5, v_identity_22_);
lean_ctor_set(v___x_91_, 6, v_activeSolvers_23_);
lean_ctor_set(v___x_91_, 7, v_relevantSymbols_25_);
lean_ctor_set(v___x_91_, 8, v_anchorRefs_x3f_26_);
lean_ctor_set(v___x_91_, 9, v_splitSource_30_);
lean_ctor_set(v___x_91_, 10, v_ematchDiagSource_31_);
lean_ctor_set(v___x_91_, 11, v_symPrios_32_);
lean_ctor_set(v___x_91_, 12, v_extensions_33_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*13, v_filterFacts_24_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*13 + 1, v_anchors_27_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*13 + 2, v_cheapCases_28_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*13 + 3, v_reportMVarIssue_29_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*13 + 4, v_debug_34_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*13 + 5, v_ematchDiag_35_);
lean_inc_ref(v_params_16_);
lean_inc_ref(v_methods_15_);
lean_inc_ref(v_sctx_14_);
lean_inc_ref(v_toContext_13_);
v___x_92_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_92_, 0, v_toContext_13_);
lean_ctor_set(v___x_92_, 1, v___x_91_);
lean_ctor_set(v___x_92_, 2, v_sctx_14_);
lean_ctor_set(v___x_92_, 3, v_methods_15_);
lean_ctor_set(v___x_92_, 4, v_params_16_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*5, v_sym_17_);
lean_inc(v_a_9_);
lean_inc_ref(v_a_8_);
lean_inc(v_a_7_);
lean_inc_ref(v_a_6_);
lean_inc(v_a_5_);
lean_inc_ref(v_a_4_);
lean_inc(v_a_3_);
v___x_93_ = lean_apply_9(v_x_1_, v___x_92_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_93_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_93_);
lean_dec_ref(v___x_93_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg___boxed(lean_object* v_x_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg(v_x_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing(lean_object* v_00_u03b1_105_, lean_object* v_x_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
return l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg(v_x_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___boxed(lean_object* v_00_u03b1_118_, lean_object* v_x_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing(v_00_u03b1_118_, v_x_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v_a_127_);
lean_dec_ref(v_a_126_);
lean_dec(v_a_125_);
lean_dec_ref(v_a_124_);
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
return v_res_129_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0(lean_object* v_opts_130_, lean_object* v_opt_131_){
_start:
{
lean_object* v_name_132_; lean_object* v_defValue_133_; lean_object* v_map_134_; lean_object* v___x_135_; 
v_name_132_ = lean_ctor_get(v_opt_131_, 0);
v_defValue_133_ = lean_ctor_get(v_opt_131_, 1);
v_map_134_ = lean_ctor_get(v_opts_130_, 0);
v___x_135_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_134_, v_name_132_);
if (!lean_is_scalar(v___x_135_))
{
lean_object* v_val_137_; 
v_val_137_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_val_137_);
lean_dec_ref_known(v___x_135_, 1);
if (lean_obj_tag(v_val_137_) == 1)
{
uint8_t v_v_138_; 
v_v_138_ = lean_ctor_get_uint8(v_val_137_, 0);
lean_dec_ref_known(v_val_137_, 0);
return v_v_138_;
}
else
{
uint8_t v___x_139_; 
lean_dec(v_val_137_);
v___x_139_ = lean_unbox(v_defValue_133_);
return v___x_139_;
}
}
else
{
uint8_t v___x_136_; 
v___x_136_ = lean_unbox(v_defValue_133_);
return v___x_136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0___boxed(lean_object* v_opts_140_, lean_object* v_opt_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0(v_opts_140_, v_opt_141_);
lean_dec_ref(v_opt_141_);
lean_dec_ref(v_opts_140_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__13(void){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Array_mkArray0___redArg();
return v___x_169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit(lean_object* v_goal_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_seq_182_; lean_object* v_goal_183_; lean_object* v_seq_186_; lean_object* v___y_188_; lean_object* v___y_189_; uint8_t v___y_190_; lean_object* v___y_191_; lean_object* v_mvarId_192_; lean_object* v___y_193_; lean_object* v___y_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___y_201_; lean_object* v_seq_230_; lean_object* v_goal_231_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v___y_240_; lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; lean_object* v___x_257_; lean_object* v___y_258_; uint8_t v___y_259_; 
v_seq_186_ = lean_box(0);
v___x_254_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_178_);
v___x_255_ = l_Lean_Meta_tactic_hygienic;
v___x_256_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0(v___x_254_, v___x_255_);
lean_dec_ref(v___x_254_);
v___x_257_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__7));
lean_inc_ref(v_goal_170_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_intros(v_goal_170_, v___x_257_, v___x_256_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
if (v___y_259_ == 0)
{
if (lean_obj_tag(v___y_258_) == 1)
{
lean_object* v_goal_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_281_; 
lean_dec_ref(v_goal_170_);
v_goal_260_ = lean_ctor_get(v___y_258_, 1);
v_isSharedCheck_281_ = !lean_is_exclusive(v___y_258_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; 
v_unused_282_ = lean_ctor_get(v___y_258_, 0);
lean_dec(v_unused_282_);
v___x_262_ = v___y_258_;
v_isShared_263_ = v_isSharedCheck_281_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_goal_260_);
lean_dec(v___y_258_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_281_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___y_264_; uint8_t v___y_265_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_internalizeAll(v_goal_260_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
if (v___y_265_ == 0)
{
lean_object* v_ref_266_; uint8_t v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_272_; 
v_ref_266_ = lean_ctor_get(v_a_178_, 2);
v___x_267_ = 0;
v___x_268_ = l_Lean_SourceInfo_fromRef(v_ref_266_, v___x_267_);
v___x_269_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__9));
v___x_270_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__10));
lean_inc(v___x_268_);
if (v_isShared_263_ == 0)
{
lean_ctor_set_tag(v___x_262_, 2);
lean_ctor_set(v___x_262_, 1, v___x_270_);
lean_ctor_set(v___x_262_, 0, v___x_268_);
v___x_272_ = v___x_262_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v___x_270_);
v___x_272_ = v_reuseFailAlloc_279_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_273_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__12));
v___x_274_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__13, &l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__13_once, _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__13);
lean_inc(v___x_268_);
v___x_275_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_275_, 0, v___x_268_);
lean_ctor_set(v___x_275_, 1, v___x_273_);
lean_ctor_set(v___x_275_, 2, v___x_274_);
v___x_276_ = l_Lean_Syntax_node2(v___x_268_, v___x_269_, v___x_272_, v___x_275_);
v___x_277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v_seq_186_);
v___x_278_ = l_List_appendTR___redArg(v_seq_186_, v___x_277_);
v_seq_230_ = v___x_278_;
v_goal_231_ = v___y_264_;
v___y_232_ = v_a_171_;
v___y_233_ = v_a_172_;
v___y_234_ = v_a_173_;
v___y_235_ = v_a_174_;
v___y_236_ = v_a_175_;
v___y_237_ = v_a_176_;
v___y_238_ = v_a_177_;
v___y_239_ = v_a_178_;
v___y_240_ = v_a_179_;
goto v___jp_229_;
}
}
else
{
uint8_t v_tag_280_; 
lean_del_object(v___x_262_);
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_264_, v_tag_280_};
return _res;
}
}
}
else
{
lean_dec(v___y_258_);
v_seq_230_ = v_seq_186_;
v_goal_231_ = v_goal_170_;
v___y_232_ = v_a_171_;
v___y_233_ = v_a_172_;
v___y_234_ = v_a_173_;
v___y_235_ = v_a_174_;
v___y_236_ = v_a_175_;
v___y_237_ = v_a_176_;
v___y_238_ = v_a_177_;
v___y_239_ = v_a_178_;
v___y_240_ = v_a_179_;
goto v___jp_229_;
}
}
else
{
uint8_t v_tag_283_; 
lean_dec_ref(v_goal_170_);
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_258_, v_tag_283_};
return _res;
}
v___jp_181_:
{
lean_object* v___x_184_; uint8_t v_tag_185_; 
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v_seq_182_);
lean_ctor_set(v___x_184_, 1, v_goal_183_);
v_tag_185_ = 0;
struct lean_results_1 _res = {v___x_184_, v_tag_185_};
return _res;
}
v___jp_187_:
{
lean_object* v___y_202_; uint8_t v___y_203_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byContra_x3f(v_mvarId_192_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
if (lean_obj_tag(v___y_202_) == 1)
{
lean_object* v_val_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
lean_dec_ref(v___y_191_);
v_val_204_ = lean_ctor_get(v___y_202_, 0);
lean_inc(v_val_204_);
lean_dec_ref_known(v___y_202_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_val_204_, v___y_190_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
lean_object* v_snd_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_225_; 
v_snd_207_ = lean_ctor_get(v___y_205_, 1);
v_isSharedCheck_225_ = !lean_is_exclusive(v___y_205_);
if (v_isSharedCheck_225_ == 0)
{
lean_object* v_unused_226_; 
v_unused_226_ = lean_ctor_get(v___y_205_, 0);
lean_dec(v_unused_226_);
v___x_209_ = v___y_205_;
v_isShared_210_ = v_isSharedCheck_225_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_snd_207_);
lean_dec(v___y_205_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_225_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_212_; 
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 0, v___y_188_);
v___x_212_ = v___x_209_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___y_188_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_snd_207_);
v___x_212_ = v_reuseFailAlloc_224_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___y_213_; uint8_t v___y_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_internalizeAll(v___x_212_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
lean_object* v_ref_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v_ref_215_ = lean_ctor_get(v___y_200_, 2);
v___x_216_ = l_Lean_SourceInfo_fromRef(v_ref_215_, v___y_190_);
v___x_217_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__5));
v___x_218_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__6));
lean_inc(v___x_216_);
v___x_219_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_219_, 0, v___x_216_);
lean_ctor_set(v___x_219_, 1, v___x_218_);
v___x_220_ = l_Lean_Syntax_node1(v___x_216_, v___x_217_, v___x_219_);
v___x_221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v_seq_186_);
v___x_222_ = l_List_appendTR___redArg(v___y_189_, v___x_221_);
v_seq_182_ = v___x_222_;
v_goal_183_ = v___y_213_;
goto v___jp_181_;
}
else
{
uint8_t v_tag_223_; 
lean_dec(v___y_189_);
v_tag_223_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_223_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_227_; 
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
v_tag_227_ = 1;
struct lean_results_1 _res = {v___y_205_, v_tag_227_};
return _res;
}
}
else
{
lean_dec(v___y_202_);
lean_dec_ref(v___y_188_);
v_seq_182_ = v___y_189_;
v_goal_183_ = v___y_191_;
goto v___jp_181_;
}
}
else
{
uint8_t v_tag_228_; 
lean_dec_ref(v___y_191_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_202_, v_tag_228_};
return _res;
}
}
v___jp_229_:
{
lean_object* v_toGoalState_241_; lean_object* v_mvarId_242_; lean_object* v___y_243_; uint8_t v___y_244_; 
v_toGoalState_241_ = lean_ctor_get(v_goal_231_, 0);
v_mvarId_242_ = lean_ctor_get(v_goal_231_, 1);
lean_inc(v_mvarId_242_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_242_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
if (v___y_244_ == 0)
{
uint8_t v___x_245_; 
v___x_245_ = l_Lean_Expr_isFalse(v___y_243_);
if (v___x_245_ == 0)
{
lean_object* v___y_246_; uint8_t v___y_247_; 
lean_inc_ref(v_toGoalState_241_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_243_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_246_ = _res.v0;
v___y_247_ = _res.v1;
}
if (v___y_247_ == 0)
{
uint8_t v___x_248_; 
v___x_248_ = lean_unbox(v___y_246_);
lean_dec(v___y_246_);
if (v___x_248_ == 0)
{
lean_object* v___y_249_; uint8_t v___y_250_; 
lean_inc(v_mvarId_242_);
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_mvarId_242_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
v___y_188_ = v_toGoalState_241_;
v___y_189_ = v_seq_230_;
v___y_190_ = v___x_245_;
v___y_191_ = v_goal_231_;
v_mvarId_192_ = v___y_249_;
v___y_193_ = v___y_232_;
v___y_194_ = v___y_233_;
v___y_195_ = v___y_234_;
v___y_196_ = v___y_235_;
v___y_197_ = v___y_236_;
v___y_198_ = v___y_237_;
v___y_199_ = v___y_238_;
v___y_200_ = v___y_239_;
v___y_201_ = v___y_240_;
goto v___jp_187_;
}
else
{
uint8_t v_tag_251_; 
lean_dec_ref(v_toGoalState_241_);
lean_dec_ref(v_goal_231_);
lean_dec(v_seq_230_);
v_tag_251_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_251_};
return _res;
}
}
else
{
lean_inc(v_mvarId_242_);
v___y_188_ = v_toGoalState_241_;
v___y_189_ = v_seq_230_;
v___y_190_ = v___x_245_;
v___y_191_ = v_goal_231_;
v_mvarId_192_ = v_mvarId_242_;
v___y_193_ = v___y_232_;
v___y_194_ = v___y_233_;
v___y_195_ = v___y_234_;
v___y_196_ = v___y_235_;
v___y_197_ = v___y_236_;
v___y_198_ = v___y_237_;
v___y_199_ = v___y_238_;
v___y_200_ = v___y_239_;
v___y_201_ = v___y_240_;
goto v___jp_187_;
}
}
else
{
uint8_t v_tag_252_; 
lean_dec_ref(v_toGoalState_241_);
lean_dec_ref(v_goal_231_);
lean_dec(v_seq_230_);
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_246_, v_tag_252_};
return _res;
}
}
else
{
lean_dec(v___y_243_);
v_seq_182_ = v_seq_230_;
v_goal_183_ = v_goal_231_;
goto v___jp_181_;
}
}
else
{
uint8_t v_tag_253_; 
lean_dec_ref(v_goal_231_);
lean_dec(v_seq_230_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_243_, v_tag_253_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___boxed(lean_object* v_goal_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit(v_goal_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
return v_res_295_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = lean_box(0);
v___x_297_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v___x_296_);
return v___x_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg(){
_start:
{
lean_object* v___x_300_; uint8_t v_tag_301_; 
v___x_300_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___closed__0);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___x_300_, v_tag_301_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg___boxed(lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0(lean_object* v_00_u03b1_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___boxed(lean_object* v_00_u03b1_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0(v_00_u03b1_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4(lean_object* v_msgData_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
lean_object* v___x_333_; lean_object* v_env_334_; uint8_t v___x_335_; lean_object* v_env_336_; lean_object* v___x_337_; lean_object* v_toCold_338_; lean_object* v_mctx_339_; lean_object* v_lctx_340_; lean_object* v_options_341_; lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v_tag_344_; 
v___x_333_ = lean_st_ref_get(v___y_331_);
v_env_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc_ref(v_env_334_);
lean_dec(v___x_333_);
v___x_335_ = 0;
v_env_336_ = l_Lean_Environment_setRecordingDeps(v_env_334_, v___x_335_);
v___x_337_ = lean_st_ref_get(v___y_329_);
v_toCold_338_ = lean_ctor_get(v___y_330_, 0);
v_mctx_339_ = lean_ctor_get(v___x_337_, 0);
lean_inc_ref(v_mctx_339_);
lean_dec(v___x_337_);
v_lctx_340_ = lean_ctor_get(v___y_328_, 2);
v_options_341_ = lean_ctor_get(v_toCold_338_, 2);
lean_inc_ref(v_options_341_);
lean_inc_ref(v_lctx_340_);
v___x_342_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_342_, 0, v_env_336_);
lean_ctor_set(v___x_342_, 1, v_mctx_339_);
lean_ctor_set(v___x_342_, 2, v_lctx_340_);
lean_ctor_set(v___x_342_, 3, v_options_341_);
v___x_343_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
lean_ctor_set(v___x_343_, 1, v_msgData_327_);
v_tag_344_ = 0;
struct lean_results_1 _res = {v___x_343_, v_tag_344_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4___boxed(lean_object* v_msgData_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4(v_msgData_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
return v_res_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg(lean_object* v_msg_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_ref_358_; lean_object* v___y_359_; uint8_t v___y_360_; lean_object* v___x_361_; uint8_t v_tag_362_; 
v_ref_358_ = lean_ctor_get(v___y_355_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4(v_msg_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
lean_inc(v_ref_358_);
v___x_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_361_, 0, v_ref_358_);
lean_ctor_set(v___x_361_, 1, v___y_359_);
v_tag_362_ = 1;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg___boxed(lean_object* v_msg_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg(v_msg_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
return v_res_369_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0(uint8_t v_suppressElabErrors_377_, lean_object* v_x_378_){
_start:
{
if (lean_obj_tag(v_x_378_) == 1)
{
lean_object* v_pre_379_; 
v_pre_379_ = lean_ctor_get(v_x_378_, 0);
switch(lean_obj_tag(v_pre_379_))
{
case 1:
{
lean_object* v_pre_380_; 
v_pre_380_ = lean_ctor_get(v_pre_379_, 0);
switch(lean_obj_tag(v_pre_380_))
{
case 0:
{
lean_object* v_str_381_; lean_object* v_str_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v_str_381_ = lean_ctor_get(v_x_378_, 1);
v_str_382_ = lean_ctor_get(v_pre_379_, 1);
v___x_383_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__0));
v___x_384_ = lean_string_dec_eq(v_str_382_, v___x_383_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_385_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2));
v___x_386_ = lean_string_dec_eq(v_str_382_, v___x_385_);
if (v___x_386_ == 0)
{
return v___x_386_;
}
else
{
lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_387_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__1));
v___x_388_ = lean_string_dec_eq(v_str_381_, v___x_387_);
if (v___x_388_ == 0)
{
return v___x_388_;
}
else
{
return v_suppressElabErrors_377_;
}
}
}
else
{
lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_389_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__2));
v___x_390_ = lean_string_dec_eq(v_str_381_, v___x_389_);
if (v___x_390_ == 0)
{
return v___x_390_;
}
else
{
return v_suppressElabErrors_377_;
}
}
}
case 1:
{
lean_object* v_pre_391_; 
v_pre_391_ = lean_ctor_get(v_pre_380_, 0);
if (lean_obj_tag(v_pre_391_) == 0)
{
lean_object* v_str_392_; lean_object* v_str_393_; lean_object* v_str_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v_str_392_ = lean_ctor_get(v_x_378_, 1);
v_str_393_ = lean_ctor_get(v_pre_379_, 1);
v_str_394_ = lean_ctor_get(v_pre_380_, 1);
v___x_395_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__3));
v___x_396_ = lean_string_dec_eq(v_str_394_, v___x_395_);
if (v___x_396_ == 0)
{
return v___x_396_;
}
else
{
lean_object* v___x_397_; uint8_t v___x_398_; 
v___x_397_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__4));
v___x_398_ = lean_string_dec_eq(v_str_393_, v___x_397_);
if (v___x_398_ == 0)
{
return v___x_398_;
}
else
{
lean_object* v___x_399_; uint8_t v___x_400_; 
v___x_399_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__5));
v___x_400_ = lean_string_dec_eq(v_str_392_, v___x_399_);
if (v___x_400_ == 0)
{
return v___x_400_;
}
else
{
return v_suppressElabErrors_377_;
}
}
}
}
else
{
uint8_t v___x_401_; 
v___x_401_ = 0;
return v___x_401_;
}
}
default: 
{
uint8_t v___x_402_; 
v___x_402_ = 0;
return v___x_402_;
}
}
}
case 0:
{
lean_object* v_str_403_; lean_object* v___x_404_; uint8_t v___x_405_; 
v_str_403_ = lean_ctor_get(v_x_378_, 1);
v___x_404_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___closed__6));
v___x_405_ = lean_string_dec_eq(v_str_403_, v___x_404_);
if (v___x_405_ == 0)
{
return v___x_405_;
}
else
{
return v_suppressElabErrors_377_;
}
}
default: 
{
uint8_t v___x_406_; 
v___x_406_ = 0;
return v___x_406_;
}
}
}
else
{
uint8_t v___x_407_; 
v___x_407_ = 0;
return v___x_407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_408_, lean_object* v_x_409_){
_start:
{
uint8_t v_suppressElabErrors_boxed_410_; uint8_t v_res_411_; lean_object* v_r_412_; 
v_suppressElabErrors_boxed_410_ = lean_unbox(v_suppressElabErrors_408_);
v_res_411_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0(v_suppressElabErrors_boxed_410_, v_x_409_);
lean_dec(v_x_409_);
v_r_412_ = lean_box(v_res_411_);
return v_r_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg(lean_object* v_ref_414_, lean_object* v_msgData_415_, uint8_t v_severity_416_, uint8_t v_isSilent_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
uint8_t v___y_424_; lean_object* v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; uint8_t v___y_429_; lean_object* v___y_430_; lean_object* v_toCold_431_; lean_object* v___y_432_; lean_object* v___y_461_; lean_object* v___y_462_; uint8_t v___y_463_; lean_object* v___y_464_; uint8_t v___y_465_; lean_object* v___y_466_; uint8_t v___y_467_; lean_object* v___y_468_; lean_object* v___y_482_; lean_object* v___y_483_; uint8_t v___y_484_; uint8_t v___y_485_; lean_object* v___y_486_; uint8_t v___y_487_; lean_object* v___y_488_; uint8_t v___y_492_; uint8_t v___y_493_; uint8_t v___x_503_; uint8_t v___y_505_; uint8_t v___x_511_; 
v___x_503_ = 2;
v___x_511_ = l_Lean_instBEqMessageSeverity_beq(v_severity_416_, v___x_503_);
if (v___x_511_ == 0)
{
v___y_505_ = v___x_511_;
goto v___jp_504_;
}
else
{
uint8_t v___x_512_; 
lean_inc_ref(v_msgData_415_);
v___x_512_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_415_);
if (v___x_512_ == 0)
{
v___y_505_ = v___x_512_;
goto v___jp_504_;
}
else
{
lean_object* v___x_513_; uint8_t v_tag_514_; 
lean_dec_ref(v_msgData_415_);
v___x_513_ = lean_box(0);
v_tag_514_ = 0;
struct lean_results_1 _res = {v___x_513_, v_tag_514_};
return _res;
}
}
v___jp_423_:
{
lean_object* v_currNamespace_433_; lean_object* v_openDecls_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v_env_439_; lean_object* v_nextMacroScope_440_; lean_object* v_ngen_441_; lean_object* v_auxDeclNGen_442_; lean_object* v_traceState_443_; lean_object* v_cache_444_; lean_object* v_recordedDeps_445_; lean_object* v_messages_446_; lean_object* v_infoState_447_; lean_object* v_snapshotTasks_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_459_; 
v_currNamespace_433_ = lean_ctor_get(v_toCold_431_, 4);
v_openDecls_434_ = lean_ctor_get(v_toCold_431_, 5);
lean_inc(v_openDecls_434_);
lean_inc(v_currNamespace_433_);
v___x_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_435_, 0, v_currNamespace_433_);
lean_ctor_set(v___x_435_, 1, v_openDecls_434_);
v___x_436_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___y_430_);
lean_inc_ref(v___y_426_);
lean_inc_ref(v___y_425_);
v___x_437_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_437_, 0, v___y_425_);
lean_ctor_set(v___x_437_, 1, v___y_427_);
lean_ctor_set(v___x_437_, 2, v___y_428_);
lean_ctor_set(v___x_437_, 3, v___y_426_);
lean_ctor_set(v___x_437_, 4, v___x_436_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*5, v___y_429_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*5 + 1, v___y_424_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*5 + 2, v_isSilent_417_);
v___x_438_ = lean_st_ref_take(v___y_432_);
v_env_439_ = lean_ctor_get(v___x_438_, 0);
v_nextMacroScope_440_ = lean_ctor_get(v___x_438_, 1);
v_ngen_441_ = lean_ctor_get(v___x_438_, 2);
v_auxDeclNGen_442_ = lean_ctor_get(v___x_438_, 3);
v_traceState_443_ = lean_ctor_get(v___x_438_, 4);
v_cache_444_ = lean_ctor_get(v___x_438_, 5);
v_recordedDeps_445_ = lean_ctor_get(v___x_438_, 6);
v_messages_446_ = lean_ctor_get(v___x_438_, 7);
v_infoState_447_ = lean_ctor_get(v___x_438_, 8);
v_snapshotTasks_448_ = lean_ctor_get(v___x_438_, 9);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_459_ == 0)
{
v___x_450_ = v___x_438_;
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_snapshotTasks_448_);
lean_inc(v_infoState_447_);
lean_inc(v_messages_446_);
lean_inc(v_recordedDeps_445_);
lean_inc(v_cache_444_);
lean_inc(v_traceState_443_);
lean_inc(v_auxDeclNGen_442_);
lean_inc(v_ngen_441_);
lean_inc(v_nextMacroScope_440_);
lean_inc(v_env_439_);
lean_dec(v___x_438_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_455_; 
v___x_452_ = lean_box(0);
v___x_453_ = l_Lean_MessageLog_add(v___x_437_, v_messages_446_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 7, v___x_453_);
v___x_455_ = v___x_450_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_env_439_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_nextMacroScope_440_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v_ngen_441_);
lean_ctor_set(v_reuseFailAlloc_458_, 3, v_auxDeclNGen_442_);
lean_ctor_set(v_reuseFailAlloc_458_, 4, v_traceState_443_);
lean_ctor_set(v_reuseFailAlloc_458_, 5, v_cache_444_);
lean_ctor_set(v_reuseFailAlloc_458_, 6, v_recordedDeps_445_);
lean_ctor_set(v_reuseFailAlloc_458_, 7, v___x_453_);
lean_ctor_set(v_reuseFailAlloc_458_, 8, v_infoState_447_);
lean_ctor_set(v_reuseFailAlloc_458_, 9, v_snapshotTasks_448_);
v___x_455_ = v_reuseFailAlloc_458_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
lean_object* v___x_456_; uint8_t v_tag_457_; 
v___x_456_ = lean_st_ref_put(v___y_432_, v___x_455_);
v_tag_457_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_457_};
return _res;
}
}
}
v___jp_460_:
{
lean_object* v_fileName_469_; lean_object* v_fileMap_470_; lean_object* v___x_471_; lean_object* v___y_472_; uint8_t v___y_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v_fileName_469_ = lean_ctor_get(v___y_464_, 0);
v_fileMap_470_ = lean_ctor_get(v___y_464_, 1);
v___x_471_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_415_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3_spec__4(v___x_471_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_470_, 2);
v___x_474_ = l_Lean_FileMap_toPosition(v_fileMap_470_, v___y_466_);
lean_dec(v___y_466_);
v___x_475_ = l_Lean_FileMap_toPosition(v_fileMap_470_, v___y_468_);
lean_dec(v___y_468_);
v___x_476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
v___x_477_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___closed__0));
if (v___y_465_ == 0)
{
lean_dec_ref(v___y_461_);
v___y_424_ = v___y_463_;
v___y_425_ = v_fileName_469_;
v___y_426_ = v___x_477_;
v___y_427_ = v___x_474_;
v___y_428_ = v___x_476_;
v___y_429_ = v___y_467_;
v___y_430_ = v___y_472_;
v_toCold_431_ = v___y_462_;
v___y_432_ = v___y_421_;
goto v___jp_423_;
}
else
{
uint8_t v___x_478_; 
lean_inc(v___y_472_);
v___x_478_ = l_Lean_MessageData_hasTag(v___y_461_, v___y_472_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; uint8_t v_tag_480_; 
lean_dec_ref_known(v___x_476_, 1);
lean_dec_ref(v___x_474_);
lean_dec(v___y_472_);
v___x_479_ = lean_box(0);
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_479_, v_tag_480_};
return _res;
}
else
{
v___y_424_ = v___y_463_;
v___y_425_ = v_fileName_469_;
v___y_426_ = v___x_477_;
v___y_427_ = v___x_474_;
v___y_428_ = v___x_476_;
v___y_429_ = v___y_467_;
v___y_430_ = v___y_472_;
v_toCold_431_ = v___y_462_;
v___y_432_ = v___y_421_;
goto v___jp_423_;
}
}
}
v___jp_481_:
{
lean_object* v___x_489_; 
v___x_489_ = l_Lean_Syntax_getTailPos_x3f(v___y_486_, v___y_487_);
lean_dec(v___y_486_);
if (!lean_is_scalar(v___x_489_))
{
lean_object* v_val_490_; 
v_val_490_ = lean_ctor_get(v___x_489_, 0);
lean_inc(v_val_490_);
lean_dec_ref_known(v___x_489_, 1);
v___y_461_ = v___y_482_;
v___y_462_ = v___y_483_;
v___y_463_ = v___y_485_;
v___y_464_ = v___y_483_;
v___y_465_ = v___y_484_;
v___y_466_ = v___y_488_;
v___y_467_ = v___y_487_;
v___y_468_ = v_val_490_;
goto v___jp_460_;
}
else
{
lean_inc(v___y_488_);
v___y_461_ = v___y_482_;
v___y_462_ = v___y_483_;
v___y_463_ = v___y_485_;
v___y_464_ = v___y_483_;
v___y_465_ = v___y_484_;
v___y_466_ = v___y_488_;
v___y_467_ = v___y_487_;
v___y_468_ = v___y_488_;
goto v___jp_460_;
}
}
v___jp_491_:
{
lean_object* v_toCold_494_; lean_object* v_ref_495_; uint8_t v_suppressElabErrors_496_; lean_object* v___x_497_; lean_object* v___f_498_; lean_object* v_ref_499_; lean_object* v___x_500_; 
v_toCold_494_ = lean_ctor_get(v___y_420_, 0);
v_ref_495_ = lean_ctor_get(v___y_420_, 2);
v_suppressElabErrors_496_ = lean_ctor_get_uint8(v___y_420_, sizeof(void*)*3 + 2);
v___x_497_ = lean_box(v_suppressElabErrors_496_);
v___f_498_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_498_, 0, v___x_497_);
v_ref_499_ = l_Lean_replaceRef(v_ref_414_, v_ref_495_);
v___x_500_ = l_Lean_Syntax_getPos_x3f(v_ref_499_, v___y_492_);
if (!lean_is_scalar(v___x_500_))
{
lean_object* v_val_502_; 
v_val_502_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_val_502_);
lean_dec_ref_known(v___x_500_, 1);
v___y_482_ = v___f_498_;
v___y_483_ = v_toCold_494_;
v___y_484_ = v_suppressElabErrors_496_;
v___y_485_ = v___y_493_;
v___y_486_ = v_ref_499_;
v___y_487_ = v___y_492_;
v___y_488_ = v_val_502_;
goto v___jp_481_;
}
else
{
lean_object* v___x_501_; 
v___x_501_ = lean_unsigned_to_nat(0u);
v___y_482_ = v___f_498_;
v___y_483_ = v_toCold_494_;
v___y_484_ = v_suppressElabErrors_496_;
v___y_485_ = v___y_493_;
v___y_486_ = v_ref_499_;
v___y_487_ = v___y_492_;
v___y_488_ = v___x_501_;
goto v___jp_481_;
}
}
v___jp_504_:
{
uint8_t v___x_506_; uint8_t v___x_507_; 
v___x_506_ = 1;
v___x_507_ = l_Lean_instBEqMessageSeverity_beq(v_severity_416_, v___x_506_);
if (v___x_507_ == 0)
{
v___y_492_ = v___y_505_;
v___y_493_ = v_severity_416_;
goto v___jp_491_;
}
else
{
lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_508_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_420_);
v___x_509_ = l_Lean_warningAsError;
v___x_510_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit_spec__0(v___x_508_, v___x_509_);
lean_dec_ref(v___x_508_);
if (v___x_510_ == 0)
{
v___y_492_ = v___y_505_;
v___y_493_ = v_severity_416_;
goto v___jp_491_;
}
else
{
v___y_492_ = v___y_505_;
v___y_493_ = v___x_503_;
goto v___jp_491_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_ref_515_, lean_object* v_msgData_516_, lean_object* v_severity_517_, lean_object* v_isSilent_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_){
_start:
{
uint8_t v_severity_boxed_524_; uint8_t v_isSilent_boxed_525_; lean_object* v_res_526_; 
v_severity_boxed_524_ = lean_unbox(v_severity_517_);
v_isSilent_boxed_525_ = lean_unbox(v_isSilent_518_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg(v_ref_515_, v_msgData_516_, v_severity_boxed_524_, v_isSilent_boxed_525_, v___y_519_, v___y_520_, v___y_521_, v___y_522_);
v_res_526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_526_, 0, _res.v0);
}
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
lean_dec(v___y_520_);
lean_dec_ref(v___y_519_);
lean_dec(v_ref_515_);
return v_res_526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2(lean_object* v_msgData_527_, uint8_t v_severity_528_, uint8_t v_isSilent_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
lean_object* v_ref_540_; 
v_ref_540_ = lean_ctor_get(v___y_537_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg(v_ref_540_, v_msgData_527_, v_severity_528_, v_isSilent_529_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2___boxed(lean_object* v_msgData_543_, lean_object* v_severity_544_, lean_object* v_isSilent_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
uint8_t v_severity_boxed_556_; uint8_t v_isSilent_boxed_557_; lean_object* v_res_558_; 
v_severity_boxed_556_ = lean_unbox(v_severity_544_);
v_isSilent_boxed_557_ = lean_unbox(v_isSilent_545_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2(v_msgData_543_, v_severity_boxed_556_, v_isSilent_boxed_557_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
lean_dec(v___y_554_);
lean_dec_ref(v___y_553_);
lean_dec(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_550_);
lean_dec_ref(v___y_549_);
lean_dec(v___y_548_);
lean_dec_ref(v___y_547_);
lean_dec(v___y_546_);
return v_res_558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2(lean_object* v_msgData_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
uint8_t v___x_570_; uint8_t v___x_571_; 
v___x_570_ = 1;
v___x_571_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2(v_msgData_559_, v___x_570_, v___x_571_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2___boxed(lean_object* v_msgData_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2(v_msgData_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
lean_dec(v___y_577_);
lean_dec_ref(v___y_576_);
lean_dec(v___y_575_);
return v_res_585_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__3(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__2));
v___x_590_ = l_Lean_stringToMessageData(v___x_589_);
return v___x_590_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__5(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__4));
v___x_593_ = l_Lean_stringToMessageData(v___x_592_);
return v___x_593_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__12(void){
_start:
{
lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_602_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__11));
v___x_603_ = l_Lean_stringToMessageData(v___x_602_);
return v___x_603_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0(lean_object* v___x_604_, lean_object* v_stx_605_, uint8_t v___x_606_, lean_object* v___x_607_, lean_object* v___x_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v___x_612_, lean_object* v___x_613_, lean_object* v___x_614_, lean_object* v___x_615_, lean_object* v_a_616_, lean_object* v_params_617_, lean_object* v_____x_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_){
_start:
{
lean_object* v_suggestions_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v_fst_654_; lean_object* v_snd_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_772_; 
v_fst_654_ = lean_ctor_get(v_____x_618_, 0);
v_snd_655_ = lean_ctor_get(v_____x_618_, 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v_____x_618_);
if (v_isSharedCheck_772_ == 0)
{
v___x_657_ = v_____x_618_;
v_isShared_658_ = v_isSharedCheck_772_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_snd_655_);
lean_inc(v_fst_654_);
lean_dec(v_____x_618_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_772_;
goto v_resetjp_656_;
}
v___jp_629_:
{
lean_object* v___x_633_; uint8_t v___x_634_; 
v___x_633_ = lean_array_get_size(v_suggestions_630_);
v___x_634_ = lean_nat_dec_eq(v___x_633_, v___x_604_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v___x_637_; lean_object* v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
v___x_635_ = lean_box(0);
v___x_636_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__0));
v___x_637_ = 4;
v___x_638_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(v_stx_605_, v_suggestions_630_, v___x_635_, v___x_636_, v___x_635_, v___x_637_, v___x_638_, v___y_631_, v___y_632_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
if (v___y_640_ == 0)
{
uint8_t v_tag_641_; lean_object* v___x_642_; 
lean_dec(v___y_639_);
v_tag_641_ = 0;
v___x_642_ = lean_box(v___x_606_);
struct lean_results_1 _res = {v___x_642_, v_tag_641_};
return _res;
}
else
{
uint8_t v_tag_643_; 
v_tag_643_ = 1;
struct lean_results_1 _res = {v___y_639_, v_tag_643_};
return _res;
}
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v___x_647_; lean_object* v___x_648_; lean_object* v___y_649_; uint8_t v___y_650_; 
v___x_644_ = lean_array_get(v___x_607_, v_suggestions_630_, v___x_608_);
lean_dec_ref(v_suggestions_630_);
v___x_645_ = lean_box(0);
v___x_646_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__1));
v___x_647_ = 4;
v___x_648_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v_stx_605_, v___x_644_, v___x_645_, v___x_646_, v___x_645_, v___x_647_, v___x_648_, v___y_631_, v___y_632_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
uint8_t v_tag_651_; lean_object* v___x_652_; 
lean_dec(v___y_649_);
v_tag_651_ = 0;
v___x_652_ = lean_box(v___x_606_);
struct lean_results_1 _res = {v___x_652_, v_tag_651_};
return _res;
}
else
{
uint8_t v_tag_653_; 
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_649_, v_tag_653_};
return _res;
}
}
}
v_resetjp_656_:
{
lean_object* v___y_659_; uint8_t v___y_660_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_run(v_snd_655_, v_a_609_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
if (lean_obj_tag(v___y_659_) == 0)
{
lean_object* v_seq_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_748_; 
v_seq_661_ = lean_ctor_get(v___y_659_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v___y_659_);
if (v_isSharedCheck_748_ == 0)
{
v___x_663_ = v___y_659_;
v_isShared_664_ = v_isSharedCheck_748_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_seq_661_);
lean_dec(v___y_659_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_748_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; lean_object* v___y_666_; uint8_t v___y_667_; 
v___x_665_ = l_List_appendTR___redArg(v_fst_654_, v_seq_661_);
lean_inc(v___x_665_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkFinishTactic(v___x_665_, v_a_610_, v___y_626_, v___y_627_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
if (v___y_667_ == 0)
{
lean_object* v___x_668_; lean_object* v_suggestions_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v_suggestions_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_738_; uint8_t v___y_739_; 
lean_inc_n(v___x_665_, 2);
v___x_668_ = l_Lean_Meta_Grind_Action_mkGrindSeq(v___x_665_);
v___x_715_ = lean_mk_empty_array_with_capacity(v___x_608_);
v___x_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_716_, 0, v_a_616_);
lean_inc_ref(v_a_611_);
lean_inc_ref(v___x_716_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt(v___x_716_, v_a_611_, v___x_665_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
if (v___y_739_ == 0)
{
uint8_t v___x_740_; 
v___x_740_ = lean_unbox(v___y_738_);
lean_dec(v___y_738_);
if (v___x_740_ == 0)
{
v_suggestions_718_ = v___x_715_;
v___y_719_ = v___y_619_;
v___y_720_ = v___y_620_;
v___y_721_ = v___y_621_;
v___y_722_ = v___y_622_;
v___y_723_ = v___y_623_;
v___y_724_ = v___y_624_;
v___y_725_ = v___y_625_;
v___y_726_ = v___y_626_;
v___y_727_ = v___y_627_;
goto v___jp_717_;
}
else
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_741_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__6));
lean_inc_ref(v___x_615_);
lean_inc_ref(v___x_614_);
lean_inc_ref(v___x_613_);
lean_inc_ref(v___x_612_);
v___x_742_ = l_Lean_Name_mkStr5(v___x_612_, v___x_613_, v___x_614_, v___x_615_, v___x_741_);
lean_inc(v___x_668_);
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
lean_ctor_set(v___x_743_, 1, v___x_668_);
v___x_744_ = lean_box(0);
v___x_745_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_745_, 0, v___x_743_);
lean_ctor_set(v___x_745_, 1, v___x_744_);
lean_ctor_set(v___x_745_, 2, v___x_744_);
lean_ctor_set(v___x_745_, 3, v___x_744_);
lean_ctor_set(v___x_745_, 4, v___x_744_);
lean_ctor_set(v___x_745_, 5, v___x_744_);
v___x_746_ = lean_array_push(v___x_715_, v___x_745_);
v_suggestions_718_ = v___x_746_;
v___y_719_ = v___y_619_;
v___y_720_ = v___y_620_;
v___y_721_ = v___y_621_;
v___y_722_ = v___y_622_;
v___y_723_ = v___y_623_;
v___y_724_ = v___y_624_;
v___y_725_ = v___y_625_;
v___y_726_ = v___y_626_;
v___y_727_ = v___y_627_;
goto v___jp_717_;
}
}
else
{
lean_dec_ref_known(v___x_716_, 1);
lean_dec_ref(v___x_715_);
lean_dec(v___x_668_);
lean_dec(v___y_666_);
lean_dec(v___x_665_);
lean_del_object(v___x_663_);
lean_del_object(v___x_657_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_stx_605_);
struct lean_results_1 _res = {v___y_738_, v___y_739_};
return _res;
}
v___jp_669_:
{
lean_object* v___x_680_; uint8_t v___x_681_; 
v___x_680_ = lean_array_get_size(v_suggestions_670_);
v___x_681_ = lean_nat_dec_eq(v___x_680_, v___x_608_);
if (v___x_681_ == 0)
{
lean_dec(v___x_668_);
lean_dec(v___x_665_);
lean_del_object(v___x_663_);
lean_del_object(v___x_657_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
v_suggestions_630_ = v_suggestions_670_;
v___y_631_ = v___y_678_;
v___y_632_ = v___y_679_;
goto v___jp_629_;
}
else
{
lean_object* v___y_682_; uint8_t v___y_683_; 
lean_dec_ref(v_suggestions_670_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkGrindNext___redArg(v___x_665_, v___y_678_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
lean_object* v_mvarId_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_712_; 
v_mvarId_684_ = lean_ctor_get(v_a_611_, 1);
v_isSharedCheck_712_ = !lean_is_exclusive(v_a_611_);
if (v_isSharedCheck_712_ == 0)
{
lean_object* v_unused_713_; 
v_unused_713_ = lean_ctor_get(v_a_611_, 0);
lean_dec(v_unused_713_);
v___x_686_ = v_a_611_;
v_isShared_687_ = v_isSharedCheck_712_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_mvarId_684_);
lean_dec(v_a_611_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_712_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_692_; 
v___x_688_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__3, &l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__3_once, _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__3);
v___x_689_ = l_Lean_MessageData_ofSyntax(v___y_682_);
v___x_690_ = l_Lean_indentD(v___x_689_);
if (v_isShared_687_ == 0)
{
lean_ctor_set_tag(v___x_686_, 8);
lean_ctor_set(v___x_686_, 1, v___x_690_);
lean_ctor_set(v___x_686_, 0, v___x_688_);
v___x_692_ = v___x_686_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v___x_690_);
v___x_692_ = v_reuseFailAlloc_711_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_693_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__5, &l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__5_once, _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__5);
if (v_isShared_658_ == 0)
{
lean_ctor_set_tag(v___x_657_, 8);
lean_ctor_set(v___x_657_, 1, v___x_693_);
lean_ctor_set(v___x_657_, 0, v___x_692_);
v___x_695_ = v___x_657_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___x_693_);
v___x_695_ = v_reuseFailAlloc_710_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_697_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set_tag(v___x_663_, 2);
lean_ctor_set(v___x_663_, 0, v_mvarId_684_);
v___x_697_ = v___x_663_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_mvarId_684_);
v___x_697_ = v_reuseFailAlloc_709_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; lean_object* v___y_699_; uint8_t v___y_700_; 
v___x_698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_698_, 0, v___x_695_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2(v___x_698_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v___y_699_ = _res.v0;
v___y_700_ = _res.v1;
}
if (v___y_700_ == 0)
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
lean_dec(v___y_699_);
v___x_701_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__6));
v___x_702_ = l_Lean_Name_mkStr5(v___x_612_, v___x_613_, v___x_614_, v___x_615_, v___x_701_);
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
lean_ctor_set(v___x_703_, 1, v___x_668_);
v___x_704_ = lean_box(0);
v___x_705_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_705_, 0, v___x_703_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
lean_ctor_set(v___x_705_, 2, v___x_704_);
lean_ctor_set(v___x_705_, 3, v___x_704_);
lean_ctor_set(v___x_705_, 4, v___x_704_);
lean_ctor_set(v___x_705_, 5, v___x_704_);
v___x_706_ = lean_mk_empty_array_with_capacity(v___x_604_);
v___x_707_ = lean_array_push(v___x_706_, v___x_705_);
v_suggestions_630_ = v___x_707_;
v___y_631_ = v___y_678_;
v___y_632_ = v___y_679_;
goto v___jp_629_;
}
else
{
uint8_t v_tag_708_; 
lean_dec(v___x_668_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec(v_stx_605_);
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_699_, v_tag_708_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_714_; 
lean_dec(v___x_668_);
lean_del_object(v___x_663_);
lean_del_object(v___x_657_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_stx_605_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___y_682_, v_tag_714_};
return _res;
}
}
}
v___jp_717_:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___y_730_; uint8_t v___y_731_; 
v___x_728_ = lean_box(0);
lean_inc(v___y_666_);
v___x_729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_729_, 0, v___y_666_);
lean_ctor_set(v___x_729_, 1, v___x_728_);
lean_inc_ref(v_a_611_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt(v___x_716_, v_a_611_, v___x_729_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
uint8_t v___x_732_; 
v___x_732_ = lean_unbox(v___y_730_);
lean_dec(v___y_730_);
if (v___x_732_ == 0)
{
lean_dec(v___y_666_);
v_suggestions_670_ = v_suggestions_718_;
v___y_671_ = v___y_719_;
v___y_672_ = v___y_720_;
v___y_673_ = v___y_721_;
v___y_674_ = v___y_722_;
v___y_675_ = v___y_723_;
v___y_676_ = v___y_724_;
v___y_677_ = v___y_725_;
v___y_678_ = v___y_726_;
v___y_679_ = v___y_727_;
goto v___jp_669_;
}
else
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_733_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__8));
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v___y_666_);
v___x_735_ = lean_box(0);
v___x_736_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_736_, 0, v___x_734_);
lean_ctor_set(v___x_736_, 1, v___x_735_);
lean_ctor_set(v___x_736_, 2, v___x_735_);
lean_ctor_set(v___x_736_, 3, v___x_735_);
lean_ctor_set(v___x_736_, 4, v___x_735_);
lean_ctor_set(v___x_736_, 5, v___x_735_);
v___x_737_ = lean_array_push(v_suggestions_718_, v___x_736_);
v_suggestions_670_ = v___x_737_;
v___y_671_ = v___y_719_;
v___y_672_ = v___y_720_;
v___y_673_ = v___y_721_;
v___y_674_ = v___y_722_;
v___y_675_ = v___y_723_;
v___y_676_ = v___y_724_;
v___y_677_ = v___y_725_;
v___y_678_ = v___y_726_;
v___y_679_ = v___y_727_;
goto v___jp_669_;
}
}
else
{
lean_dec_ref(v_suggestions_718_);
lean_dec(v___x_668_);
lean_dec(v___y_666_);
lean_dec(v___x_665_);
lean_del_object(v___x_663_);
lean_del_object(v___x_657_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_stx_605_);
struct lean_results_1 _res = {v___y_730_, v___y_731_};
return _res;
}
}
}
else
{
uint8_t v_tag_747_; 
lean_dec(v___x_665_);
lean_del_object(v___x_663_);
lean_del_object(v___x_657_);
lean_dec_ref(v_a_616_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_stx_605_);
v_tag_747_ = 1;
struct lean_results_1 _res = {v___y_666_, v_tag_747_};
return _res;
}
}
}
else
{
lean_object* v_gs_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_770_; 
lean_del_object(v___x_657_);
lean_dec(v_fst_654_);
lean_dec_ref(v_a_616_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_stx_605_);
v_gs_749_ = lean_ctor_get(v___y_659_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v___y_659_);
if (v_isSharedCheck_770_ == 0)
{
v___x_751_ = v___y_659_;
v_isShared_752_ = v_isSharedCheck_770_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_gs_749_);
lean_dec(v___y_659_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_770_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
if (lean_obj_tag(v_gs_749_) == 1)
{
lean_object* v_head_753_; lean_object* v___x_755_; 
v_head_753_ = lean_ctor_get(v_gs_749_, 0);
lean_inc(v_head_753_);
lean_dec_ref_known(v_gs_749_, 2);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 0, v_head_753_);
v___x_755_ = v___x_751_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_head_753_);
v___x_755_ = v_reuseFailAlloc_766_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___y_756_; uint8_t v___y_757_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkResult(v_params_617_, v___x_755_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
if (v___y_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___y_759_; uint8_t v___y_760_; 
v___x_758_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Result_toErrorMessageData(v___y_756_, v___x_758_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
lean_object* v___y_761_; uint8_t v___y_762_; uint8_t v_tag_763_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg(v___y_759_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
v_tag_763_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_763_};
return _res;
}
else
{
uint8_t v_tag_764_; 
v_tag_764_ = 1;
struct lean_results_1 _res = {v___y_759_, v_tag_764_};
return _res;
}
}
else
{
uint8_t v_tag_765_; 
v_tag_765_ = 1;
struct lean_results_1 _res = {v___y_756_, v_tag_765_};
return _res;
}
}
}
else
{
lean_object* v___x_767_; 
lean_del_object(v___x_751_);
lean_dec(v_gs_749_);
v___x_767_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__12, &l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__12_once, _init_l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___closed__12);
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg(v___x_767_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
}
}
}
}
else
{
uint8_t v_tag_771_; 
lean_del_object(v___x_657_);
lean_dec(v_fst_654_);
lean_dec_ref(v_a_616_);
lean_dec_ref(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_stx_605_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_771_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___boxed(lean_object** _args){
lean_object* v___x_773_ = _args[0];
lean_object* v_stx_774_ = _args[1];
lean_object* v___x_775_ = _args[2];
lean_object* v___x_776_ = _args[3];
lean_object* v___x_777_ = _args[4];
lean_object* v_a_778_ = _args[5];
lean_object* v_a_779_ = _args[6];
lean_object* v_a_780_ = _args[7];
lean_object* v___x_781_ = _args[8];
lean_object* v___x_782_ = _args[9];
lean_object* v___x_783_ = _args[10];
lean_object* v___x_784_ = _args[11];
lean_object* v_a_785_ = _args[12];
lean_object* v_params_786_ = _args[13];
lean_object* v_____x_787_ = _args[14];
lean_object* v___y_788_ = _args[15];
lean_object* v___y_789_ = _args[16];
lean_object* v___y_790_ = _args[17];
lean_object* v___y_791_ = _args[18];
lean_object* v___y_792_ = _args[19];
lean_object* v___y_793_ = _args[20];
lean_object* v___y_794_ = _args[21];
lean_object* v___y_795_ = _args[22];
lean_object* v___y_796_ = _args[23];
lean_object* v___y_797_ = _args[24];
_start:
{
uint8_t v___x_45922__boxed_798_; lean_object* v_res_799_; 
v___x_45922__boxed_798_ = lean_unbox(v___x_775_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0(v___x_773_, v_stx_774_, v___x_45922__boxed_798_, v___x_776_, v___x_777_, v_a_778_, v_a_779_, v_a_780_, v___x_781_, v___x_782_, v___x_783_, v___x_784_, v_a_785_, v_params_786_, v_____x_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v_params_786_);
lean_dec_ref(v_a_779_);
lean_dec(v___x_777_);
lean_dec_ref(v___x_776_);
lean_dec(v___x_773_);
return v_res_799_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__1(uint8_t v_sym_800_, lean_object* v_a_801_, lean_object* v___f_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
if (v_sym_800_ == 0)
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_813_ = lean_box(0);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
lean_ctor_set(v___x_814_, 1, v_a_801_);
lean_inc(v___y_811_);
lean_inc_ref(v___y_810_);
lean_inc(v___y_809_);
lean_inc_ref(v___y_808_);
lean_inc(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v___y_805_);
lean_inc_ref(v___y_804_);
lean_inc(v___y_803_);
v___x_815_ = lean_apply_11(v___f_802_, v___x_814_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_815_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_815_);
lean_dec_ref(v___x_815_);
return _res;
}
else
{
lean_object* v___y_816_; uint8_t v___y_817_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit(v_a_801_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
lean_object* v___x_818_; 
lean_inc(v___y_811_);
lean_inc_ref(v___y_810_);
lean_inc(v___y_809_);
lean_inc_ref(v___y_808_);
lean_inc(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v___y_805_);
lean_inc_ref(v___y_804_);
lean_inc(v___y_803_);
v___x_818_ = lean_apply_11(v___f_802_, v___y_816_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_818_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_818_);
lean_dec_ref(v___x_818_);
return _res;
}
else
{
uint8_t v_tag_819_; 
lean_dec_ref(v___f_802_);
v_tag_819_ = 1;
struct lean_results_1 _res = {v___y_816_, v_tag_819_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__1___boxed(lean_object* v_sym_820_, lean_object* v_a_821_, lean_object* v___f_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
uint8_t v_sym_boxed_833_; lean_object* v_res_834_; 
v_sym_boxed_833_ = lean_unbox(v_sym_820_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__1(v_sym_boxed_833_, v_a_821_, v___f_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
return v_res_834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__2(lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
lean_object* v___y_845_; uint8_t v___y_846_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_liftGrindM___redArg(v___y_835_, v___y_836_, v___y_837_, v___y_840_, v___y_841_, v___y_842_, v___y_843_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
uint8_t v___x_847_; 
v___x_847_ = lean_unbox(v___y_845_);
lean_dec(v___y_845_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; uint8_t v_tag_849_; 
v___x_848_ = lean_box(0);
v_tag_849_ = 0;
struct lean_results_1 _res = {v___x_848_, v_tag_849_};
return _res;
}
else
{
lean_object* v___x_850_; 
v___x_850_ = lean_box(0);
return l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(v___x_850_, v___y_837_, v___y_840_, v___y_841_, v___y_842_, v___y_843_);
}
}
else
{
uint8_t v_tag_853_; 
v_tag_853_ = 1;
struct lean_results_1 _res = {v___y_845_, v_tag_853_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__2___boxed(lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
lean_object* v_res_864_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__2(v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__3(lean_object* v___x_865_, lean_object* v___x_866_, lean_object* v_stx_867_, uint8_t v___x_868_, lean_object* v___x_869_, lean_object* v___x_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v___x_873_, lean_object* v___x_874_, lean_object* v___x_875_, lean_object* v___x_876_, lean_object* v_a_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
lean_object* v_ref_887_; lean_object* v___y_888_; uint8_t v___y_889_; 
v_ref_887_ = lean_ctor_get(v___y_884_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkFinish(v___x_865_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
lean_object* v___y_890_; uint8_t v___y_891_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(v___y_879_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
lean_object* v_params_892_; uint8_t v_sym_893_; lean_object* v___x_894_; lean_object* v___f_895_; lean_object* v___x_896_; lean_object* v___y_897_; lean_object* v___f_898_; lean_object* v___y_899_; uint8_t v___y_900_; 
v_params_892_ = lean_ctor_get(v___y_878_, 4);
v_sym_893_ = lean_ctor_get_uint8(v___y_878_, sizeof(void*)*5);
v___x_894_ = lean_box(v___x_868_);
lean_inc_ref(v_params_892_);
v___f_895_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__0___boxed), 25, 14);
lean_closure_set(v___f_895_, 0, v___x_866_);
lean_closure_set(v___f_895_, 1, v_stx_867_);
lean_closure_set(v___f_895_, 2, v___x_894_);
lean_closure_set(v___f_895_, 3, v___x_869_);
lean_closure_set(v___f_895_, 4, v___x_870_);
lean_closure_set(v___f_895_, 5, v___y_888_);
lean_closure_set(v___f_895_, 6, v_a_871_);
lean_closure_set(v___f_895_, 7, v_a_872_);
lean_closure_set(v___f_895_, 8, v___x_873_);
lean_closure_set(v___f_895_, 9, v___x_874_);
lean_closure_set(v___f_895_, 10, v___x_875_);
lean_closure_set(v___f_895_, 11, v___x_876_);
lean_closure_set(v___f_895_, 12, v_a_877_);
lean_closure_set(v___f_895_, 13, v_params_892_);
v___x_896_ = lean_box(v_sym_893_);
v___y_897_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__1___boxed), 13, 3);
lean_closure_set(v___y_897_, 0, v___x_896_);
lean_closure_set(v___y_897_, 1, v___y_890_);
lean_closure_set(v___y_897_, 2, v___f_895_);
v___f_898_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__2___boxed), 10, 1);
lean_closure_set(v___f_898_, 0, v___y_897_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_withTracing___redArg(v___f_898_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v___y_899_ = _res.v0;
v___y_900_ = _res.v1;
}
lean_dec_ref(v___y_878_);
struct lean_results_1 _res = {v___y_899_, v___y_900_};
return _res;
}
else
{
uint8_t v_tag_901_; 
lean_dec(v___y_888_);
lean_dec_ref(v___y_878_);
lean_dec_ref(v_a_877_);
lean_dec_ref(v___x_876_);
lean_dec_ref(v___x_875_);
lean_dec_ref(v___x_874_);
lean_dec_ref(v___x_873_);
lean_dec_ref(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v___x_870_);
lean_dec_ref(v___x_869_);
lean_dec(v_stx_867_);
lean_dec(v___x_866_);
v_tag_901_ = 1;
struct lean_results_1 _res = {v___y_890_, v_tag_901_};
return _res;
}
}
else
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v_tag_906_; 
lean_dec_ref(v___y_878_);
lean_dec_ref(v_a_877_);
lean_dec_ref(v___x_876_);
lean_dec_ref(v___x_875_);
lean_dec_ref(v___x_874_);
lean_dec_ref(v___x_873_);
lean_dec_ref(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v___x_870_);
lean_dec_ref(v___x_869_);
lean_dec(v_stx_867_);
lean_dec(v___x_866_);
v___x_902_ = lean_io_error_to_string(v___y_888_);
v___x_903_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
v___x_904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
lean_inc(v_ref_887_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v_ref_887_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v_tag_906_ = 1;
struct lean_results_1 _res = {v___x_905_, v_tag_906_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__3___boxed(lean_object** _args){
lean_object* v___x_907_ = _args[0];
lean_object* v___x_908_ = _args[1];
lean_object* v_stx_909_ = _args[2];
lean_object* v___x_910_ = _args[3];
lean_object* v___x_911_ = _args[4];
lean_object* v___x_912_ = _args[5];
lean_object* v_a_913_ = _args[6];
lean_object* v_a_914_ = _args[7];
lean_object* v___x_915_ = _args[8];
lean_object* v___x_916_ = _args[9];
lean_object* v___x_917_ = _args[10];
lean_object* v___x_918_ = _args[11];
lean_object* v_a_919_ = _args[12];
lean_object* v___y_920_ = _args[13];
lean_object* v___y_921_ = _args[14];
lean_object* v___y_922_ = _args[15];
lean_object* v___y_923_ = _args[16];
lean_object* v___y_924_ = _args[17];
lean_object* v___y_925_ = _args[18];
lean_object* v___y_926_ = _args[19];
lean_object* v___y_927_ = _args[20];
lean_object* v___y_928_ = _args[21];
_start:
{
uint8_t v___x_46406__boxed_929_; lean_object* v_res_930_; 
v___x_46406__boxed_929_ = lean_unbox(v___x_910_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__3(v___x_907_, v___x_908_, v_stx_909_, v___x_46406__boxed_929_, v___x_911_, v___x_912_, v_a_913_, v_a_914_, v___x_915_, v___x_916_, v___x_917_, v___x_918_, v_a_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_930_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
return v_res_930_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4(lean_object* v___x_932_, lean_object* v___x_933_, lean_object* v_stx_934_, uint8_t v___x_935_, lean_object* v___x_936_, lean_object* v___x_937_, lean_object* v___x_938_, lean_object* v___x_939_, lean_object* v___x_940_, lean_object* v___x_941_, lean_object* v_only_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v___y_952_; uint8_t v___y_953_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_getPreservedParams(v___x_932_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v___y_952_ = _res.v0;
v___y_953_ = _res.v1;
}
if (v___y_953_ == 0)
{
lean_object* v___y_954_; uint8_t v___y_955_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(v___y_944_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
if (v___y_955_ == 0)
{
lean_object* v___x_956_; lean_object* v___y_957_; uint8_t v___y_958_; 
v___x_956_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_liftGrindM___redArg(v___x_956_, v___y_943_, v___y_944_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v___y_957_ = _res.v0;
v___y_958_ = _res.v1;
}
if (v___y_958_ == 0)
{
lean_object* v_params_959_; uint8_t v___y_961_; 
v_params_959_ = lean_ctor_get(v___y_943_, 4);
lean_inc_ref(v_params_959_);
if (!lean_is_scalar(v_only_942_))
{
v___y_961_ = v___x_935_;
goto v___jp_960_;
}
else
{
uint8_t v___x_967_; 
v___x_967_ = 0;
v___y_961_ = v___x_967_;
goto v___jp_960_;
}
v___jp_960_:
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___y_965_; uint8_t v___y_966_; 
v___x_962_ = lean_unsigned_to_nat(10000u);
v___x_963_ = lean_box(v___x_935_);
v___f_964_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__3___boxed), 22, 13);
lean_closure_set(v___f_964_, 0, v___x_962_);
lean_closure_set(v___f_964_, 1, v___x_933_);
lean_closure_set(v___f_964_, 2, v_stx_934_);
lean_closure_set(v___f_964_, 3, v___x_963_);
lean_closure_set(v___f_964_, 4, v___x_936_);
lean_closure_set(v___f_964_, 5, v___x_937_);
lean_closure_set(v___f_964_, 6, v___y_952_);
lean_closure_set(v___f_964_, 7, v___y_954_);
lean_closure_set(v___f_964_, 8, v___x_938_);
lean_closure_set(v___f_964_, 9, v___x_939_);
lean_closure_set(v___f_964_, 10, v___x_940_);
lean_closure_set(v___f_964_, 11, v___x_941_);
lean_closure_set(v___f_964_, 12, v___y_957_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_withParams___redArg(v_params_959_, v___x_932_, v___y_961_, v___f_964_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v___y_965_ = _res.v0;
v___y_966_ = _res.v1;
}
lean_dec_ref(v___y_943_);
struct lean_results_1 _res = {v___y_965_, v___y_966_};
return _res;
}
}
else
{
uint8_t v_tag_968_; 
lean_dec(v___y_954_);
lean_dec(v___y_952_);
lean_dec_ref(v___y_943_);
lean_dec_ref(v___x_941_);
lean_dec_ref(v___x_940_);
lean_dec_ref(v___x_939_);
lean_dec_ref(v___x_938_);
lean_dec(v___x_937_);
lean_dec_ref(v___x_936_);
lean_dec(v_stx_934_);
lean_dec(v___x_933_);
v_tag_968_ = 1;
struct lean_results_1 _res = {v___y_957_, v_tag_968_};
return _res;
}
}
else
{
uint8_t v_tag_969_; 
lean_dec(v___y_952_);
lean_dec_ref(v___y_943_);
lean_dec_ref(v___x_941_);
lean_dec_ref(v___x_940_);
lean_dec_ref(v___x_939_);
lean_dec_ref(v___x_938_);
lean_dec(v___x_937_);
lean_dec_ref(v___x_936_);
lean_dec(v_stx_934_);
lean_dec(v___x_933_);
v_tag_969_ = 1;
struct lean_results_1 _res = {v___y_954_, v_tag_969_};
return _res;
}
}
else
{
uint8_t v_tag_970_; 
lean_dec_ref(v___y_943_);
lean_dec_ref(v___x_941_);
lean_dec_ref(v___x_940_);
lean_dec_ref(v___x_939_);
lean_dec_ref(v___x_938_);
lean_dec(v___x_937_);
lean_dec_ref(v___x_936_);
lean_dec(v_stx_934_);
lean_dec(v___x_933_);
v_tag_970_ = 1;
struct lean_results_1 _res = {v___y_952_, v_tag_970_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___boxed(lean_object** _args){
lean_object* v___x_971_ = _args[0];
lean_object* v___x_972_ = _args[1];
lean_object* v_stx_973_ = _args[2];
lean_object* v___x_974_ = _args[3];
lean_object* v___x_975_ = _args[4];
lean_object* v___x_976_ = _args[5];
lean_object* v___x_977_ = _args[6];
lean_object* v___x_978_ = _args[7];
lean_object* v___x_979_ = _args[8];
lean_object* v___x_980_ = _args[9];
lean_object* v_only_981_ = _args[10];
lean_object* v___y_982_ = _args[11];
lean_object* v___y_983_ = _args[12];
lean_object* v___y_984_ = _args[13];
lean_object* v___y_985_ = _args[14];
lean_object* v___y_986_ = _args[15];
lean_object* v___y_987_ = _args[16];
lean_object* v___y_988_ = _args[17];
lean_object* v___y_989_ = _args[18];
lean_object* v___y_990_ = _args[19];
_start:
{
uint8_t v___x_46516__boxed_991_; lean_object* v_res_992_; 
v___x_46516__boxed_991_ = lean_unbox(v___x_974_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4(v___x_971_, v___x_972_, v_stx_973_, v___x_46516__boxed_991_, v___x_975_, v___x_976_, v___x_977_, v___x_978_, v___x_979_, v___x_980_, v_only_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec(v_only_981_);
lean_dec_ref(v___x_971_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__1(size_t v_sz_993_, size_t v_i_994_, lean_object* v_bs_995_){
_start:
{
uint8_t v___x_996_; 
v___x_996_ = lean_usize_dec_lt(v_i_994_, v_sz_993_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; 
v___x_997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_997_, 0, v_bs_995_);
return v___x_997_;
}
else
{
lean_object* v_v_998_; lean_object* v___x_999_; lean_object* v_bs_x27_1000_; size_t v___x_1001_; size_t v___x_1002_; lean_object* v___x_1003_; 
v_v_998_ = lean_array_uget(v_bs_995_, v_i_994_);
v___x_999_ = lean_unsigned_to_nat(0u);
v_bs_x27_1000_ = lean_array_uset(v_bs_995_, v_i_994_, v___x_999_);
v___x_1001_ = ((size_t)1ULL);
v___x_1002_ = lean_usize_add(v_i_994_, v___x_1001_);
v___x_1003_ = lean_array_uset(v_bs_x27_1000_, v_i_994_, v_v_998_);
v_i_994_ = v___x_1002_;
v_bs_995_ = v___x_1003_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__1___boxed(lean_object* v_sz_1005_, lean_object* v_i_1006_, lean_object* v_bs_1007_){
_start:
{
size_t v_sz_boxed_1008_; size_t v_i_boxed_1009_; lean_object* v_res_1010_; 
v_sz_boxed_1008_ = lean_unbox_usize(v_sz_1005_);
lean_dec(v_sz_1005_);
v_i_boxed_1009_ = lean_unbox_usize(v_i_1006_);
lean_dec(v_i_1006_);
v_res_1010_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__1(v_sz_boxed_1008_, v_i_boxed_1009_, v_bs_1007_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace(lean_object* v_stx_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1030_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__0));
v___x_1031_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__1));
v___x_1032_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__2));
v___x_1033_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_symInit___closed__3));
v___x_1034_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1));
lean_inc(v_stx_1020_);
v___x_1035_ = l_Lean_Syntax_isOfKind(v_stx_1020_, v___x_1034_);
if (v___x_1035_ == 0)
{
lean_dec(v_stx_1020_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; size_t v_sz_1041_; size_t v___x_1042_; lean_object* v___x_1043_; 
v___x_1038_ = lean_unsigned_to_nat(1u);
v___x_1039_ = l_Lean_Syntax_getArg(v_stx_1020_, v___x_1038_);
v___x_1040_ = l_Lean_Syntax_getArgs(v___x_1039_);
lean_dec(v___x_1039_);
v_sz_1041_ = lean_array_size(v___x_1040_);
v___x_1042_ = ((size_t)0ULL);
v___x_1043_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__1(v_sz_1041_, v___x_1042_, v___x_1040_);
if (!lean_is_scalar(v___x_1043_))
{
lean_object* v_val_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1098_; 
v_val_1046_ = lean_ctor_get(v___x_1043_, 0);
v_isSharedCheck_1098_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1048_ = v___x_1043_;
v_isShared_1049_ = v_isSharedCheck_1098_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_val_1046_);
lean_dec(v___x_1043_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1098_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v_only_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1073_; lean_object* v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1050_ = l_Lean_Meta_Tactic_TryThis_instInhabitedSuggestion_default;
v___x_1051_ = lean_unsigned_to_nat(0u);
v___x_1087_ = lean_unsigned_to_nat(2u);
v___x_1088_ = l_Lean_Syntax_getArg(v_stx_1020_, v___x_1087_);
v___x_1089_ = l_Lean_Syntax_isNone(v___x_1088_);
if (v___x_1089_ == 0)
{
uint8_t v___x_1090_; 
lean_inc(v___x_1088_);
v___x_1090_ = l_Lean_Syntax_matchesNull(v___x_1088_, v___x_1038_);
if (v___x_1090_ == 0)
{
lean_dec(v___x_1088_);
lean_del_object(v___x_1048_);
lean_dec(v_val_1046_);
lean_dec(v_stx_1020_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
}
else
{
lean_object* v_only_1093_; lean_object* v___x_1095_; 
v_only_1093_ = l_Lean_Syntax_getArg(v___x_1088_, v___x_1051_);
lean_dec(v___x_1088_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 0, v_only_1093_);
v___x_1095_ = v___x_1048_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_only_1093_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
v_only_1069_ = v___x_1095_;
v___y_1070_ = v_a_1021_;
v___y_1071_ = v_a_1022_;
v___y_1072_ = v_a_1023_;
v___y_1073_ = v_a_1024_;
v___y_1074_ = v_a_1025_;
v___y_1075_ = v_a_1026_;
v___y_1076_ = v_a_1027_;
v___y_1077_ = v_a_1028_;
goto v___jp_1068_;
}
}
}
else
{
lean_object* v___x_1097_; 
lean_dec(v___x_1088_);
lean_del_object(v___x_1048_);
v___x_1097_ = lean_box(0);
v_only_1069_ = v___x_1097_;
v___y_1070_ = v_a_1021_;
v___y_1071_ = v_a_1022_;
v___y_1072_ = v_a_1023_;
v___y_1073_ = v_a_1024_;
v___y_1074_ = v_a_1025_;
v___y_1075_ = v_a_1026_;
v___y_1076_ = v_a_1027_;
v___y_1077_ = v_a_1028_;
goto v___jp_1068_;
}
v___jp_1052_:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___f_1065_; 
v___x_1063_ = l_Lean_Syntax_TSepArray_getElems___redArg(v___y_1062_);
lean_dec_ref(v___y_1062_);
v___x_1064_ = lean_box(v___x_1035_);
v___f_1065_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___lam__4___boxed), 20, 11);
lean_closure_set(v___f_1065_, 0, v___x_1063_);
lean_closure_set(v___f_1065_, 1, v___x_1038_);
lean_closure_set(v___f_1065_, 2, v_stx_1020_);
lean_closure_set(v___f_1065_, 3, v___x_1064_);
lean_closure_set(v___f_1065_, 4, v___x_1050_);
lean_closure_set(v___f_1065_, 5, v___x_1051_);
lean_closure_set(v___f_1065_, 6, v___x_1030_);
lean_closure_set(v___f_1065_, 7, v___x_1031_);
lean_closure_set(v___f_1065_, 8, v___x_1032_);
lean_closure_set(v___f_1065_, 9, v___x_1033_);
lean_closure_set(v___f_1065_, 10, v___y_1053_);
return l_Lean_Elab_Tactic_Grind_withConfigItems___redArg(v_val_1046_, v___f_1065_, v___y_1059_, v___y_1057_, v___y_1056_, v___y_1061_, v___y_1060_, v___y_1058_, v___y_1055_, v___y_1054_);
}
v___jp_1068_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1078_ = lean_unsigned_to_nat(3u);
v___x_1079_ = l_Lean_Syntax_getArg(v_stx_1020_, v___x_1078_);
v___x_1080_ = l_Lean_Syntax_isNone(v___x_1079_);
if (v___x_1080_ == 0)
{
uint8_t v___x_1081_; 
lean_inc(v___x_1079_);
v___x_1081_ = l_Lean_Syntax_matchesNull(v___x_1079_, v___x_1078_);
if (v___x_1081_ == 0)
{
lean_dec(v___x_1079_);
lean_dec(v_only_1069_);
lean_dec(v_val_1046_);
lean_dec(v_stx_1020_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
}
else
{
lean_object* v___x_1084_; lean_object* v_params_x3f_1085_; 
v___x_1084_ = l_Lean_Syntax_getArg(v___x_1079_, v___x_1038_);
lean_dec(v___x_1079_);
v_params_x3f_1085_ = l_Lean_Syntax_getArgs(v___x_1084_);
lean_dec(v___x_1084_);
v___y_1053_ = v_only_1069_;
v___y_1054_ = v___y_1077_;
v___y_1055_ = v___y_1076_;
v___y_1056_ = v___y_1072_;
v___y_1057_ = v___y_1071_;
v___y_1058_ = v___y_1075_;
v___y_1059_ = v___y_1070_;
v___y_1060_ = v___y_1074_;
v___y_1061_ = v___y_1073_;
v___y_1062_ = v_params_x3f_1085_;
goto v___jp_1052_;
}
}
else
{
lean_object* v___x_1086_; 
lean_dec(v___x_1079_);
v___x_1086_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__2));
v___y_1053_ = v_only_1069_;
v___y_1054_ = v___y_1077_;
v___y_1055_ = v___y_1076_;
v___y_1056_ = v___y_1072_;
v___y_1057_ = v___y_1071_;
v___y_1058_ = v___y_1075_;
v___y_1059_ = v___y_1070_;
v___y_1060_ = v___y_1074_;
v___y_1061_ = v___y_1073_;
v___y_1062_ = v___x_1086_;
goto v___jp_1052_;
}
}
}
}
else
{
lean_dec(v_stx_1020_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__0___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___boxed(lean_object* v_stx_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_){
_start:
{
lean_object* v_res_1109_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace(v_stx_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_);
v_res_1109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1109_, 0, _res.v0);
}
lean_dec(v_a_1107_);
lean_dec_ref(v_a_1106_);
lean_dec(v_a_1105_);
lean_dec_ref(v_a_1104_);
lean_dec(v_a_1103_);
lean_dec_ref(v_a_1102_);
lean_dec(v_a_1101_);
lean_dec_ref(v_a_1100_);
return v_res_1109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3(lean_object* v_00_u03b1_1110_, lean_object* v_msg_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___redArg(v_msg_1111_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3___boxed(lean_object* v_00_u03b1_1124_, lean_object* v_msg_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__3(v_00_u03b1_1124_, v_msg_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
v_res_1136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1136_, 0, _res.v0);
}
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
lean_dec(v___y_1126_);
return v_res_1136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3(lean_object* v_ref_1137_, lean_object* v_msgData_1138_, uint8_t v_severity_1139_, uint8_t v_isSilent_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___redArg(v_ref_1137_, v_msgData_1138_, v_severity_1139_, v_isSilent_1140_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3___boxed(lean_object* v_ref_1153_, lean_object* v_msgData_1154_, lean_object* v_severity_1155_, lean_object* v_isSilent_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
uint8_t v_severity_boxed_1167_; uint8_t v_isSilent_boxed_1168_; lean_object* v_res_1169_; 
v_severity_boxed_1167_ = lean_unbox(v_severity_1155_);
v_isSilent_boxed_1168_ = lean_unbox(v_isSilent_1156_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace_spec__2_spec__2_spec__3(v_ref_1153_, v_msgData_1154_, v_severity_boxed_1167_, v_isSilent_boxed_1168_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
v_res_1169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1169_, 0, _res.v0);
}
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec(v_ref_1153_);
return v_res_1169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1(){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
v___x_1210_ = l_Lean_Elab_Tactic_Grind_grindTacElabAttribute;
v___x_1211_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___closed__1));
v___x_1212_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___closed__14));
v___x_1213_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1210_, v___x_1211_, v___x_1212_, v___x_1213_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___boxed(lean_object* v_a_1216_){
_start:
{
lean_object* v_res_1217_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1();
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
return v_res_1217_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Config(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Param(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Finish(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_CollectParams(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Trace(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_Param(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Finish(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_CollectParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace___regBuiltin___private_Lean_Elab_Tactic_Grind_Trace_0__Lean_Elab_Tactic_Grind_evalFinishTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Grind_Trace(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Grind_Config(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Grind_Param(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Finish(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_CollectParams(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Grind_Trace(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Grind_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Grind_Param(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Finish(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_CollectParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Grind_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Grind_Trace(builtin);
}
#ifdef __cplusplus
}
#endif
