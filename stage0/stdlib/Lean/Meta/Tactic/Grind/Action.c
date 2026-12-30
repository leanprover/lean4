// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Action
// Imports: public import Lean.Meta.Tactic.Grind.Types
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_intersperseTR___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_saveState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isMaxHeartbeat(lean_object*);
uint8_t l_Lean_Exception_isMaxRecDepth(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_mbtc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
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
struct lean_results_1 l_Lean_MVarId_admit(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_ActionResult_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "closed "};
static const lean_object* l_Lean_Meta_Grind_ActionResult_toMessageData___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_ActionResult_toMessageData___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_ActionResult_toMessageData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_ActionResult_toMessageData___closed__1;
static const lean_string_object l_Lean_Meta_Grind_ActionResult_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "stuck "};
static const lean_object* l_Lean_Meta_Grind_ActionResult_toMessageData___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_ActionResult_toMessageData___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_ActionResult_toMessageData___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_ActionResult_toMessageData___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ActionResult_toMessageData(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_instToMessageDataActionResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_ActionResult_toMessageData, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_instToMessageDataActionResult___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instToMessageDataActionResult___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_instToMessageDataActionResult = (const lean_object*)&l_Lean_Meta_Grind_instToMessageDataActionResult___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skip___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skip___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skip(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skip___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_Action_done___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_Action_done___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_done___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_done___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_done___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_done(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_done___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_andThen___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_andThen___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_andThen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_andThen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_instAndThen___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_instAndThen___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Action_instAndThen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_instAndThen___lam__0___boxed, .m_arity = 15, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_instAndThen___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_instAndThen___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Action_instAndThen = (const lean_object*)&l_Lean_Meta_Grind_Action_instAndThen___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_orElse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_orElse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_orElse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_instOrElse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_instOrElse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Action_instOrElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_instOrElse___lam__0___boxed, .m_arity = 15, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_instOrElse___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_instOrElse___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Action_instOrElse = (const lean_object*)&l_Lean_Meta_Grind_Action_instOrElse___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loopRef___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loopRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loopRef___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loopRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loopRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loopRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_Action_run___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_Grind_Action_run___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Grind_Action_run___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_Action_run___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Action_run___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sorry"};
static const lean_object* l_Lean_Meta_Grind_Action_run___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(129, 71, 141, 15, 124, 86, 0, 175)}};
static const lean_object* l_Lean_Meta_Grind_Action_run___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_run___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Action_run___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_run___lam__0___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_run___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_run___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skipIfNA___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skipIfNA___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skipIfNA(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skipIfNA___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "grindStep"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindStep___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__0_value),LEAN_SCALAR_PTR_LITERAL(197, 239, 5, 217, 230, 199, 187, 87)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindStep___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__1_value;
static const lean_array_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindStep___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindStep___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__3_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindStep___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindStep___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__4_value),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__2_value)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindStep___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindStep(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_TGrindStep_getTactic(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_mkGrindSeq_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindStep___closed__4_value),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__0_value)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSeq"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(158, 229, 98, 59, 247, 194, 34, 174)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "grindSeq1Indented"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(35, 114, 22, 139, 17, 175, 241, 184)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq(lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 7, .m_data = "grind·_"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 208, 22, 131, 194, 122, 241, 171)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "·"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "done"};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 96, 222, 221, 183, 249, 85, 65)}};
static const lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mkGrindNext___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mkGrindNext(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 134, 107, 245, 63, 193, 1, 88)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "skip"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(206, 95, 123, 110, 162, 109, 248, 53)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_group___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_group___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_group(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_group___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_ungroup_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_ungroup___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "next"};
static const lean_object* l_Lean_Meta_Grind_Action_ungroup___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 67, 127, 148, 132, 17, 131, 108)}};
static const lean_object* l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_ungroup___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_ungroup___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_ungroup(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_ungroup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_concatTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_concatTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_closeWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_closeWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_saveStateIfTracing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_saveStateIfTracing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkSeqAt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkSeqAt___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkSeqAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkSeqAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_recordIfNeeded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_recordIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_terminalAction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_terminalAction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_terminalAction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_terminalAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "generated tactic cannot close the goal"};
static const lean_object* l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\nInitial goal\n"};
static const lean_object* l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkTactic___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkTactic___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkTactic(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_solverAction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_solverAction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_solverAction___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_solverAction___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_solverAction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_solverAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mbtc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mbtc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "mbtc"};
static const lean_object* l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Action_run___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 68, 23, 157, 222, 224, 232, 238)}};
static const lean_object* l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mbtc___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mbtc___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Action_mbtc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_mbtc___lam__1___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_mbtc___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_mbtc___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mbtc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mbtc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__1(lean_object* v_a_1_, lean_object* v_a_2_){
_start:
{
if (!lean_is_scalar(v_a_1_))
{
lean_object* v_head_4_; lean_object* v_tail_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_14_; 
v_head_4_ = lean_ctor_get(v_a_1_, 0);
v_tail_5_ = lean_ctor_get(v_a_1_, 1);
v_isSharedCheck_14_ = !lean_is_exclusive(v_a_1_);
if (v_isSharedCheck_14_ == 0)
{
v___x_7_ = v_a_1_;
v_isShared_8_ = v_isSharedCheck_14_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_tail_5_);
lean_inc(v_head_4_);
lean_dec(v_a_1_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_14_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v_mvarId_9_; lean_object* v___x_11_; 
v_mvarId_9_ = lean_ctor_get(v_head_4_, 1);
lean_inc(v_mvarId_9_);
lean_dec(v_head_4_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 1, v_a_2_);
lean_ctor_set(v___x_7_, 0, v_mvarId_9_);
v___x_11_ = v___x_7_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_13_; 
v_reuseFailAlloc_13_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_13_, 0, v_mvarId_9_);
lean_ctor_set(v_reuseFailAlloc_13_, 1, v_a_2_);
v___x_11_ = v_reuseFailAlloc_13_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
v_a_1_ = v_tail_5_;
v_a_2_ = v___x_11_;
goto _start;
}
}
}
else
{
lean_object* v___x_3_; 
v___x_3_ = l_List_reverse___redArg(v_a_2_);
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__0(lean_object* v_a_15_, lean_object* v_a_16_){
_start:
{
if (!lean_is_scalar(v_a_15_))
{
lean_object* v_head_18_; lean_object* v_tail_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_28_; 
v_head_18_ = lean_ctor_get(v_a_15_, 0);
v_tail_19_ = lean_ctor_get(v_a_15_, 1);
v_isSharedCheck_28_ = !lean_is_exclusive(v_a_15_);
if (v_isSharedCheck_28_ == 0)
{
v___x_21_ = v_a_15_;
v_isShared_22_ = v_isSharedCheck_28_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_tail_19_);
lean_inc(v_head_18_);
lean_dec(v_a_15_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_28_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_23_; lean_object* v___x_25_; 
v___x_23_ = l_Lean_MessageData_ofSyntax(v_head_18_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 1, v_a_16_);
lean_ctor_set(v___x_21_, 0, v___x_23_);
v___x_25_ = v___x_21_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_27_, 1, v_a_16_);
v___x_25_ = v_reuseFailAlloc_27_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
v_a_15_ = v_tail_19_;
v_a_16_ = v___x_25_;
goto _start;
}
}
}
else
{
lean_object* v___x_17_; 
v___x_17_ = l_List_reverse___redArg(v_a_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__2(lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
if (!lean_is_scalar(v_a_29_))
{
lean_object* v_head_32_; lean_object* v_tail_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_42_; 
v_head_32_ = lean_ctor_get(v_a_29_, 0);
v_tail_33_ = lean_ctor_get(v_a_29_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v_a_29_);
if (v_isSharedCheck_42_ == 0)
{
v___x_35_ = v_a_29_;
v_isShared_36_ = v_isSharedCheck_42_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_tail_33_);
lean_inc(v_head_32_);
lean_dec(v_a_29_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_42_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_37_; lean_object* v___x_39_; 
v___x_37_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_37_, 0, v_head_32_);
if (v_isShared_36_ == 0)
{
lean_ctor_set(v___x_35_, 1, v_a_30_);
lean_ctor_set(v___x_35_, 0, v___x_37_);
v___x_39_ = v___x_35_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_37_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v_a_30_);
v___x_39_ = v_reuseFailAlloc_41_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
v_a_29_ = v_tail_33_;
v_a_30_ = v___x_39_;
goto _start;
}
}
}
else
{
lean_object* v___x_31_; 
v___x_31_ = l_List_reverse___redArg(v_a_30_);
return v___x_31_;
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_ActionResult_toMessageData___closed__1(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = ((lean_object*)(l_Lean_Meta_Grind_ActionResult_toMessageData___closed__0));
v___x_45_ = l_Lean_stringToMessageData(v___x_44_);
return v___x_45_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_ActionResult_toMessageData___closed__3(void){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = ((lean_object*)(l_Lean_Meta_Grind_ActionResult_toMessageData___closed__2));
v___x_48_ = l_Lean_stringToMessageData(v___x_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ActionResult_toMessageData(lean_object* v_x_49_){
_start:
{
if (lean_ptr_tag(v_x_49_) == 0)
{
lean_object* v_seq_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_seq_50_ = lean_ctor_get(v_x_49_, 0);
lean_inc(v_seq_50_);
lean_dec_ref_known(v_x_49_, 1);
v___x_51_ = lean_obj_once(&l_Lean_Meta_Grind_ActionResult_toMessageData___closed__1, &l_Lean_Meta_Grind_ActionResult_toMessageData___closed__1_once, _init_l_Lean_Meta_Grind_ActionResult_toMessageData___closed__1);
v___x_52_ = lean_box(0);
v___x_53_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__0(v_seq_50_, v___x_52_);
v___x_54_ = l_Lean_MessageData_ofList(v___x_53_);
v___x_55_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_51_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
return v___x_55_;
}
else
{
lean_object* v_gs_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v_gs_56_ = lean_ctor_get(v_x_49_, 0);
lean_inc(v_gs_56_);
lean_dec_ref_known(v_x_49_, 1);
v___x_57_ = lean_obj_once(&l_Lean_Meta_Grind_ActionResult_toMessageData___closed__3, &l_Lean_Meta_Grind_ActionResult_toMessageData___closed__3_once, _init_l_Lean_Meta_Grind_ActionResult_toMessageData___closed__3);
v___x_58_ = lean_box(0);
v___x_59_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__1(v_gs_56_, v___x_58_);
v___x_60_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_ActionResult_toMessageData_spec__2(v___x_59_, v___x_58_);
v___x_61_ = l_Lean_MessageData_ofList(v___x_60_);
v___x_62_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_57_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
return v___x_62_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skip___redArg(lean_object* v_goal_65_, lean_object* v_kp_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
lean_object* v___x_77_; 
lean_inc(v_a_75_);
lean_inc_ref(v_a_74_);
lean_inc(v_a_73_);
lean_inc_ref(v_a_72_);
lean_inc(v_a_71_);
lean_inc_ref(v_a_70_);
lean_inc(v_a_69_);
lean_inc_ref(v_a_68_);
lean_inc(v_a_67_);
v___x_77_ = lean_apply_11(v_kp_66_, v_goal_65_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_77_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_77_);
lean_dec_ref(v___x_77_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skip___redArg___boxed(lean_object* v_goal_78_, lean_object* v_kp_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_skip___redArg(v_goal_78_, v_kp_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skip(lean_object* v_goal_91_, lean_object* v_x_92_, lean_object* v_kp_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v___x_104_; 
lean_inc(v_a_102_);
lean_inc_ref(v_a_101_);
lean_inc(v_a_100_);
lean_inc_ref(v_a_99_);
lean_inc(v_a_98_);
lean_inc_ref(v_a_97_);
lean_inc(v_a_96_);
lean_inc_ref(v_a_95_);
lean_inc(v_a_94_);
v___x_104_ = lean_apply_11(v_kp_93_, v_goal_91_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_104_);
lean_dec_ref(v___x_104_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skip___boxed(lean_object* v_goal_105_, lean_object* v_x_106_, lean_object* v_kp_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_skip(v_goal_105_, v_x_106_, v_kp_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_x_106_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_done___redArg(lean_object* v_goal_121_, lean_object* v_kna_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_toGoalState_133_; uint8_t v_inconsistent_134_; 
v_toGoalState_133_ = lean_ctor_get(v_goal_121_, 0);
v_inconsistent_134_ = lean_ctor_get_uint8(v_toGoalState_133_, sizeof(void*)*22 + 8);
if (v_inconsistent_134_ == 0)
{
lean_object* v___x_135_; 
lean_inc(v_a_131_);
lean_inc_ref(v_a_130_);
lean_inc(v_a_129_);
lean_inc_ref(v_a_128_);
lean_inc(v_a_127_);
lean_inc_ref(v_a_126_);
lean_inc(v_a_125_);
lean_inc_ref(v_a_124_);
lean_inc(v_a_123_);
v___x_135_ = lean_apply_11(v_kna_122_, v_goal_121_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_135_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_135_);
lean_dec_ref(v___x_135_);
return _res;
}
else
{
lean_object* v___x_136_; uint8_t v_tag_137_; 
lean_dec_ref(v_kna_122_);
lean_dec_ref(v_goal_121_);
v___x_136_ = ((lean_object*)(l_Lean_Meta_Grind_Action_done___redArg___closed__0));
v_tag_137_ = 0;
struct lean_results_1 _res = {v___x_136_, v_tag_137_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_done___redArg___boxed(lean_object* v_goal_138_, lean_object* v_kna_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_done___redArg(v_goal_138_, v_kna_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec(v_a_146_);
lean_dec_ref(v_a_145_);
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
return v_res_150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_done(lean_object* v_goal_151_, lean_object* v_kna_152_, lean_object* v_x_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
return l_Lean_Meta_Grind_Action_done___redArg(v_goal_151_, v_kna_152_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_done___boxed(lean_object* v_goal_166_, lean_object* v_kna_167_, lean_object* v_x_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_done(v_goal_166_, v_kna_167_, v_x_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_x_168_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_andThen___lam__0(lean_object* v_y_180_, lean_object* v_kp_181_, lean_object* v_goal_x27_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; 
lean_inc(v___y_191_);
lean_inc_ref(v___y_190_);
lean_inc(v___y_189_);
lean_inc_ref(v___y_188_);
lean_inc(v___y_187_);
lean_inc_ref(v___y_186_);
lean_inc(v___y_185_);
lean_inc_ref(v___y_184_);
lean_inc(v___y_183_);
lean_inc_ref(v_kp_181_);
v___x_193_ = lean_apply_13(v_y_180_, v_goal_x27_182_, v_kp_181_, v_kp_181_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_193_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_193_);
lean_dec_ref(v___x_193_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_andThen___lam__0___boxed(lean_object* v_y_194_, lean_object* v_kp_195_, lean_object* v_goal_x27_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_){
_start:
{
lean_object* v_res_207_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_andThen___lam__0(v_y_194_, v_kp_195_, v_goal_x27_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_);
v_res_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_207_, 0, _res.v0);
}
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
lean_dec(v___y_203_);
lean_dec_ref(v___y_202_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v___y_199_);
lean_dec_ref(v___y_198_);
lean_dec(v___y_197_);
return v_res_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_andThen(lean_object* v_x_208_, lean_object* v_y_209_, lean_object* v_goal_210_, lean_object* v_kna_211_, lean_object* v_kp_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v___f_223_; lean_object* v___x_224_; 
v___f_223_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_andThen___lam__0___boxed), 13, 2);
lean_closure_set(v___f_223_, 0, v_y_209_);
lean_closure_set(v___f_223_, 1, v_kp_212_);
lean_inc(v_a_221_);
lean_inc_ref(v_a_220_);
lean_inc(v_a_219_);
lean_inc_ref(v_a_218_);
lean_inc(v_a_217_);
lean_inc_ref(v_a_216_);
lean_inc(v_a_215_);
lean_inc_ref(v_a_214_);
lean_inc(v_a_213_);
v___x_224_ = lean_apply_13(v_x_208_, v_goal_210_, v_kna_211_, v___f_223_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_224_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_224_);
lean_dec_ref(v___x_224_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_andThen___boxed(lean_object* v_x_225_, lean_object* v_y_226_, lean_object* v_goal_227_, lean_object* v_kna_228_, lean_object* v_kp_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_andThen(v_x_225_, v_y_226_, v_goal_227_, v_kna_228_, v_kp_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_instAndThen___lam__0(lean_object* v_x_241_, lean_object* v_y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_box(0);
v___x_257_ = lean_apply_1(v_y_242_, v___x_256_);
return l_Lean_Meta_Grind_Action_andThen(v_x_241_, v___x_257_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_instAndThen___lam__0___boxed(lean_object* v_x_260_, lean_object* v_y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_instAndThen___lam__0(v_x_260_, v_y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
lean_dec(v___y_269_);
lean_dec_ref(v___y_268_);
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
return v_res_275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_orElse___lam__0(lean_object* v_y_278_, lean_object* v_kna_279_, lean_object* v_kp_280_, lean_object* v_goal_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v___x_292_; 
lean_inc(v___y_290_);
lean_inc_ref(v___y_289_);
lean_inc(v___y_288_);
lean_inc_ref(v___y_287_);
lean_inc(v___y_286_);
lean_inc_ref(v___y_285_);
lean_inc(v___y_284_);
lean_inc_ref(v___y_283_);
lean_inc(v___y_282_);
v___x_292_ = lean_apply_13(v_y_278_, v_goal_281_, v_kna_279_, v_kp_280_, v___y_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_292_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_292_);
lean_dec_ref(v___x_292_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_orElse___lam__0___boxed(lean_object* v_y_293_, lean_object* v_kna_294_, lean_object* v_kp_295_, lean_object* v_goal_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_orElse___lam__0(v_y_293_, v_kna_294_, v_kp_295_, v_goal_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_);
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
return v_res_307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_orElse(lean_object* v_x_308_, lean_object* v_y_309_, lean_object* v_goal_310_, lean_object* v_kna_311_, lean_object* v_kp_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v___f_323_; lean_object* v___x_324_; 
lean_inc_ref(v_kp_312_);
v___f_323_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_orElse___lam__0___boxed), 14, 3);
lean_closure_set(v___f_323_, 0, v_y_309_);
lean_closure_set(v___f_323_, 1, v_kna_311_);
lean_closure_set(v___f_323_, 2, v_kp_312_);
lean_inc(v_a_321_);
lean_inc_ref(v_a_320_);
lean_inc(v_a_319_);
lean_inc_ref(v_a_318_);
lean_inc(v_a_317_);
lean_inc_ref(v_a_316_);
lean_inc(v_a_315_);
lean_inc_ref(v_a_314_);
lean_inc(v_a_313_);
v___x_324_ = lean_apply_13(v_x_308_, v_goal_310_, v___f_323_, v_kp_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_324_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_324_);
lean_dec_ref(v___x_324_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_orElse___boxed(lean_object* v_x_325_, lean_object* v_y_326_, lean_object* v_goal_327_, lean_object* v_kna_328_, lean_object* v_kp_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_orElse(v_x_325_, v_y_326_, v_goal_327_, v_kna_328_, v_kp_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v_a_338_);
lean_dec_ref(v_a_337_);
lean_dec(v_a_336_);
lean_dec_ref(v_a_335_);
lean_dec(v_a_334_);
lean_dec_ref(v_a_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
lean_dec(v_a_330_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_instOrElse___lam__0(lean_object* v_x_341_, lean_object* v_y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_box(0);
v___x_357_ = lean_apply_1(v_y_342_, v___x_356_);
return l_Lean_Meta_Grind_Action_orElse(v_x_341_, v___x_357_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_instOrElse___lam__0___boxed(lean_object* v_x_360_, lean_object* v_y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_res_375_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_instOrElse___lam__0(v_x_360_, v_y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loop___redArg___lam__0___boxed(lean_object* v_n_378_, lean_object* v_x_379_, lean_object* v_kp_380_, lean_object* v_goal_x27_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_res_392_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_loop___redArg___lam__0(v_n_378_, v_x_379_, v_kp_380_, v_goal_x27_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
v_res_392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_392_, 0, _res.v0);
}
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_386_);
lean_dec_ref(v___y_385_);
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v___y_382_);
lean_dec(v_n_378_);
return v_res_392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loop___redArg(lean_object* v_n_393_, lean_object* v_x_394_, lean_object* v_goal_395_, lean_object* v_kp_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v___y_413_; lean_object* v___y_423_; lean_object* v_zero_428_; uint8_t v_isZero_429_; 
v_zero_428_ = lean_unsigned_to_nat(0u);
v_isZero_429_ = lean_nat_dec_eq(v_n_393_, v_zero_428_);
if (v_isZero_429_ == 1)
{
lean_object* v___x_430_; 
lean_dec_ref(v_x_394_);
lean_inc(v_a_405_);
lean_inc_ref(v_a_404_);
lean_inc(v_a_403_);
lean_inc_ref(v_a_402_);
lean_inc(v_a_401_);
lean_inc_ref(v_a_400_);
lean_inc(v_a_399_);
lean_inc_ref(v_a_398_);
lean_inc(v_a_397_);
lean_inc_ref(v_goal_395_);
v___x_430_ = lean_apply_11(v_kp_396_, v_goal_395_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, lean_box(0));
v___y_423_ = v___x_430_;
goto v___jp_422_;
}
else
{
lean_object* v_one_431_; lean_object* v_n_432_; lean_object* v___f_433_; lean_object* v___x_434_; 
v_one_431_ = lean_unsigned_to_nat(1u);
v_n_432_ = lean_nat_sub(v_n_393_, v_one_431_);
lean_inc_ref(v_kp_396_);
lean_inc_ref(v_x_394_);
v___f_433_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_loop___redArg___lam__0___boxed), 14, 3);
lean_closure_set(v___f_433_, 0, v_n_432_);
lean_closure_set(v___f_433_, 1, v_x_394_);
lean_closure_set(v___f_433_, 2, v_kp_396_);
lean_inc(v_a_405_);
lean_inc_ref(v_a_404_);
lean_inc(v_a_403_);
lean_inc_ref(v_a_402_);
lean_inc(v_a_401_);
lean_inc_ref(v_a_400_);
lean_inc(v_a_399_);
lean_inc_ref(v_a_398_);
lean_inc(v_a_397_);
lean_inc_ref(v_goal_395_);
v___x_434_ = lean_apply_13(v_x_394_, v_goal_395_, v_kp_396_, v___f_433_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, lean_box(0));
v___y_423_ = v___x_434_;
goto v___jp_422_;
}
v___jp_407_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v_tag_411_; 
v___x_408_ = lean_box(0);
v___x_409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_409_, 0, v_goal_395_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
v___jp_412_:
{
lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v___x_414_ = l_Lean_Exception_toMessageData(v___y_413_);
lean_dec_ref(v___y_413_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_400_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
uint8_t v_verbose_417_; 
v_verbose_417_ = lean_ctor_get_uint8(v___y_415_, 0);
lean_dec(v___y_415_);
if (v_verbose_417_ == 0)
{
lean_dec_ref(v___x_414_);
goto v___jp_407_;
}
else
{
lean_object* v___y_418_; uint8_t v___y_419_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_414_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
lean_dec(v___y_418_);
goto v___jp_407_;
}
else
{
uint8_t v_tag_420_; 
lean_dec_ref(v_goal_395_);
v_tag_420_ = 1;
struct lean_results_1 _res = {v___y_418_, v_tag_420_};
return _res;
}
}
}
else
{
uint8_t v_tag_421_; 
lean_dec_ref(v___x_414_);
lean_dec_ref(v_goal_395_);
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_421_};
return _res;
}
}
v___jp_422_:
{
if (lean_ptr_tag(v___y_423_) == 0)
{
lean_dec_ref(v_goal_395_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_423_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_423_);
lean_dec_ref(v___y_423_);
return _res;
}
else
{
lean_object* v_a_424_; uint8_t v___x_425_; 
v_a_424_ = lean_ctor_get(v___y_423_, 0);
v___x_425_ = l_Lean_Exception_isInterrupt(v_a_424_);
if (v___x_425_ == 0)
{
uint8_t v___x_426_; 
lean_inc(v_a_424_);
v___x_426_ = l_Lean_Exception_isMaxHeartbeat(v_a_424_);
if (v___x_426_ == 0)
{
uint8_t v___x_427_; 
lean_inc(v_a_424_);
v___x_427_ = l_Lean_Exception_isMaxRecDepth(v_a_424_);
if (v___x_427_ == 0)
{
lean_dec_ref(v_goal_395_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_423_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_423_);
lean_dec_ref(v___y_423_);
return _res;
}
else
{
lean_inc(v_a_424_);
lean_dec_ref_known(v___y_423_, 1);
v___y_413_ = v_a_424_;
goto v___jp_412_;
}
}
else
{
lean_inc(v_a_424_);
lean_dec_ref_known(v___y_423_, 1);
v___y_413_ = v_a_424_;
goto v___jp_412_;
}
}
else
{
lean_dec_ref(v_goal_395_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_423_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_423_);
lean_dec_ref(v___y_423_);
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loop___redArg___lam__0(lean_object* v_n_435_, lean_object* v_x_436_, lean_object* v_kp_437_, lean_object* v_goal_x27_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
return l_Lean_Meta_Grind_Action_loop___redArg(v_n_435_, v_x_436_, v_goal_x27_438_, v_kp_437_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loop___redArg___boxed(lean_object* v_n_451_, lean_object* v_x_452_, lean_object* v_goal_453_, lean_object* v_kp_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_loop___redArg(v_n_451_, v_x_452_, v_goal_453_, v_kp_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
lean_dec(v_a_455_);
lean_dec(v_n_451_);
return v_res_465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loop(lean_object* v_n_466_, lean_object* v_x_467_, lean_object* v_goal_468_, lean_object* v_x_469_, lean_object* v_kp_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
return l_Lean_Meta_Grind_Action_loop___redArg(v_n_466_, v_x_467_, v_goal_468_, v_kp_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loop___boxed(lean_object* v_n_483_, lean_object* v_x_484_, lean_object* v_goal_485_, lean_object* v_x_486_, lean_object* v_kp_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_loop(v_n_483_, v_x_484_, v_goal_485_, v_x_486_, v_kp_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v_a_496_);
lean_dec_ref(v_a_495_);
lean_dec(v_a_494_);
lean_dec_ref(v_a_493_);
lean_dec(v_a_492_);
lean_dec_ref(v_a_491_);
lean_dec(v_a_490_);
lean_dec_ref(v_a_489_);
lean_dec(v_a_488_);
lean_dec_ref(v_x_486_);
lean_dec(v_n_483_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loopRef___redArg___lam__0___boxed(lean_object* v_n_499_, lean_object* v_x_500_, lean_object* v_kp_501_, lean_object* v_goal_x27_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
lean_object* v_res_513_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_loopRef___redArg___lam__0(v_n_499_, v_x_500_, v_kp_501_, v_goal_x27_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v_res_513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_513_, 0, _res.v0);
}
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
lean_dec(v___y_503_);
lean_dec(v_n_499_);
return v_res_513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loopRef___redArg(lean_object* v_n_514_, lean_object* v_x_515_, lean_object* v_goal_516_, lean_object* v_kp_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
lean_object* v_zero_528_; uint8_t v_isZero_529_; 
v_zero_528_ = lean_unsigned_to_nat(0u);
v_isZero_529_ = lean_nat_dec_eq(v_n_514_, v_zero_528_);
if (v_isZero_529_ == 1)
{
lean_object* v___x_530_; 
lean_dec_ref(v_x_515_);
lean_inc(v_a_526_);
lean_inc_ref(v_a_525_);
lean_inc(v_a_524_);
lean_inc_ref(v_a_523_);
lean_inc(v_a_522_);
lean_inc_ref(v_a_521_);
lean_inc(v_a_520_);
lean_inc_ref(v_a_519_);
lean_inc(v_a_518_);
v___x_530_ = lean_apply_11(v_kp_517_, v_goal_516_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_530_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_530_);
lean_dec_ref(v___x_530_);
return _res;
}
else
{
lean_object* v_one_531_; lean_object* v_n_532_; lean_object* v___f_533_; lean_object* v___x_534_; 
v_one_531_ = lean_unsigned_to_nat(1u);
v_n_532_ = lean_nat_sub(v_n_514_, v_one_531_);
lean_inc_ref(v_kp_517_);
lean_inc_ref(v_x_515_);
v___f_533_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_loopRef___redArg___lam__0___boxed), 14, 3);
lean_closure_set(v___f_533_, 0, v_n_532_);
lean_closure_set(v___f_533_, 1, v_x_515_);
lean_closure_set(v___f_533_, 2, v_kp_517_);
lean_inc(v_a_526_);
lean_inc_ref(v_a_525_);
lean_inc(v_a_524_);
lean_inc_ref(v_a_523_);
lean_inc(v_a_522_);
lean_inc_ref(v_a_521_);
lean_inc(v_a_520_);
lean_inc_ref(v_a_519_);
lean_inc(v_a_518_);
v___x_534_ = lean_apply_13(v_x_515_, v_goal_516_, v_kp_517_, v___f_533_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_534_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_534_);
lean_dec_ref(v___x_534_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loopRef___redArg___lam__0(lean_object* v_n_535_, lean_object* v_x_536_, lean_object* v_kp_537_, lean_object* v_goal_x27_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
return l_Lean_Meta_Grind_Action_loopRef___redArg(v_n_535_, v_x_536_, v_goal_x27_538_, v_kp_537_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loopRef___redArg___boxed(lean_object* v_n_551_, lean_object* v_x_552_, lean_object* v_goal_553_, lean_object* v_kp_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v_res_565_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_loopRef___redArg(v_n_551_, v_x_552_, v_goal_553_, v_kp_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
v_res_565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_565_, 0, _res.v0);
}
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec(v_n_551_);
return v_res_565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_loopRef(lean_object* v_n_566_, lean_object* v_x_567_, lean_object* v_goal_568_, lean_object* v_x_569_, lean_object* v_kp_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
return l_Lean_Meta_Grind_Action_loopRef___redArg(v_n_566_, v_x_567_, v_goal_568_, v_kp_570_, v_a_571_, v_a_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_loopRef___boxed(lean_object* v_n_583_, lean_object* v_x_584_, lean_object* v_goal_585_, lean_object* v_x_586_, lean_object* v_kp_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_){
_start:
{
lean_object* v_res_598_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_loopRef(v_n_583_, v_x_584_, v_goal_585_, v_x_586_, v_kp_587_, v_a_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
v_res_598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_598_, 0, _res.v0);
}
lean_dec(v_a_596_);
lean_dec_ref(v_a_595_);
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
lean_dec(v_a_588_);
lean_dec_ref(v_x_586_);
lean_dec(v_n_583_);
return v_res_598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_run___lam__0(lean_object* v_goal_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_){
_start:
{
lean_object* v_toGoalState_621_; uint8_t v_inconsistent_622_; 
v_toGoalState_621_ = lean_ctor_get(v_goal_610_, 0);
v_inconsistent_622_ = lean_ctor_get_uint8(v_toGoalState_621_, sizeof(void*)*22 + 8);
if (v_inconsistent_622_ == 0)
{
lean_object* v_mvarId_623_; uint8_t v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
v_mvarId_623_ = lean_ctor_get(v_goal_610_, 1);
v___x_624_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_612_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___y_627_; uint8_t v___y_628_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_612_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
uint8_t v_trace_634_; 
v_trace_634_ = lean_ctor_get_uint8(v___y_625_, sizeof(void*)*19);
lean_dec(v___y_625_);
if (v_trace_634_ == 0)
{
lean_dec(v___y_627_);
goto v___jp_629_;
}
else
{
uint8_t v_useSorry_635_; 
v_useSorry_635_ = lean_ctor_get_uint8(v___y_627_, sizeof(void*)*19 + 31);
lean_dec(v___y_627_);
if (v_useSorry_635_ == 0)
{
goto v___jp_629_;
}
else
{
lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_654_; 
lean_inc(v_mvarId_623_);
v_isSharedCheck_654_ = !lean_is_exclusive(v_goal_610_);
if (v_isSharedCheck_654_ == 0)
{
lean_object* v_unused_655_; lean_object* v_unused_656_; 
v_unused_655_ = lean_ctor_get(v_goal_610_, 1);
lean_dec(v_unused_655_);
v_unused_656_ = lean_ctor_get(v_goal_610_, 0);
lean_dec(v_unused_656_);
v___x_637_ = v_goal_610_;
v_isShared_638_ = v_isSharedCheck_654_;
goto v_resetjp_636_;
}
else
{
lean_dec(v_goal_610_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_654_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___y_639_; uint8_t v___y_640_; 
{
struct lean_results_1 _res = l_Lean_MVarId_admit(v_mvarId_623_, v___x_624_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
if (v___y_640_ == 0)
{
lean_object* v_ref_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_646_; 
lean_dec(v___y_639_);
v_ref_641_ = lean_ctor_get(v___y_618_, 2);
v___x_642_ = l_Lean_SourceInfo_fromRef(v_ref_641_, v_inconsistent_622_);
v___x_643_ = ((lean_object*)(l_Lean_Meta_Grind_Action_run___lam__0___closed__4));
v___x_644_ = ((lean_object*)(l_Lean_Meta_Grind_Action_run___lam__0___closed__5));
lean_inc(v___x_642_);
if (v_isShared_638_ == 0)
{
lean_ctor_set_tag(v___x_637_, 2);
lean_ctor_set(v___x_637_, 1, v___x_643_);
lean_ctor_set(v___x_637_, 0, v___x_642_);
v___x_646_ = v___x_637_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v___x_643_);
v___x_646_ = v_reuseFailAlloc_652_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; uint8_t v_tag_651_; 
v___x_647_ = l_Lean_Syntax_node1(v___x_642_, v___x_644_, v___x_646_);
v___x_648_ = lean_box(0);
v___x_649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_649_, 0, v___x_647_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
v___x_650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
v_tag_651_ = 0;
struct lean_results_1 _res = {v___x_650_, v_tag_651_};
return _res;
}
}
else
{
uint8_t v_tag_653_; 
lean_del_object(v___x_637_);
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_639_, v_tag_653_};
return _res;
}
}
}
}
v___jp_629_:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v_tag_633_; 
v___x_630_ = lean_box(0);
v___x_631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_631_, 0, v_goal_610_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
v_tag_633_ = 0;
struct lean_results_1 _res = {v___x_632_, v_tag_633_};
return _res;
}
}
else
{
uint8_t v_tag_657_; 
lean_dec(v___y_625_);
lean_dec_ref(v_goal_610_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_627_, v_tag_657_};
return _res;
}
}
else
{
uint8_t v_tag_658_; 
lean_dec_ref(v_goal_610_);
v_tag_658_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_658_};
return _res;
}
}
else
{
lean_object* v___x_659_; uint8_t v_tag_660_; 
lean_dec_ref(v_goal_610_);
v___x_659_ = ((lean_object*)(l_Lean_Meta_Grind_Action_done___redArg___closed__0));
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_run___lam__0___boxed(lean_object* v_goal_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
lean_object* v_res_672_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_run___lam__0(v_goal_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
v_res_672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_672_, 0, _res.v0);
}
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
return v_res_672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_run(lean_object* v_goal_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_k_686_; lean_object* v___x_687_; 
v_k_686_ = ((lean_object*)(l_Lean_Meta_Grind_Action_run___closed__0));
lean_inc(v_a_684_);
lean_inc_ref(v_a_683_);
lean_inc(v_a_682_);
lean_inc_ref(v_a_681_);
lean_inc(v_a_680_);
lean_inc_ref(v_a_679_);
lean_inc(v_a_678_);
lean_inc_ref(v_a_677_);
lean_inc(v_a_676_);
v___x_687_ = lean_apply_13(v_a_675_, v_goal_674_, v_k_686_, v_k_686_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_687_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_687_);
lean_dec_ref(v___x_687_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_run___boxed(lean_object* v_goal_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_res_700_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_run(v_goal_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v_res_700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_700_, 0, _res.v0);
}
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_a_696_);
lean_dec_ref(v_a_695_);
lean_dec(v_a_694_);
lean_dec_ref(v_a_693_);
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_a_690_);
return v_res_700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skipIfNA___redArg(lean_object* v_x_701_, lean_object* v_goal_702_, lean_object* v_kp_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_){
_start:
{
lean_object* v___x_714_; 
lean_inc(v_a_712_);
lean_inc_ref(v_a_711_);
lean_inc(v_a_710_);
lean_inc_ref(v_a_709_);
lean_inc(v_a_708_);
lean_inc_ref(v_a_707_);
lean_inc(v_a_706_);
lean_inc_ref(v_a_705_);
lean_inc(v_a_704_);
lean_inc_ref(v_kp_703_);
v___x_714_ = lean_apply_13(v_x_701_, v_goal_702_, v_kp_703_, v_kp_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_714_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_714_);
lean_dec_ref(v___x_714_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skipIfNA___redArg___boxed(lean_object* v_x_715_, lean_object* v_goal_716_, lean_object* v_kp_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_skipIfNA___redArg(v_x_715_, v_goal_716_, v_kp_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
lean_dec(v_a_720_);
lean_dec_ref(v_a_719_);
lean_dec(v_a_718_);
return v_res_728_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_skipIfNA(lean_object* v_x_729_, lean_object* v_goal_730_, lean_object* v_x_731_, lean_object* v_kp_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_){
_start:
{
lean_object* v___x_743_; 
lean_inc(v_a_741_);
lean_inc_ref(v_a_740_);
lean_inc(v_a_739_);
lean_inc_ref(v_a_738_);
lean_inc(v_a_737_);
lean_inc_ref(v_a_736_);
lean_inc(v_a_735_);
lean_inc_ref(v_a_734_);
lean_inc(v_a_733_);
lean_inc_ref(v_kp_732_);
v___x_743_ = lean_apply_13(v_x_729_, v_goal_730_, v_kp_732_, v_kp_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_743_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_743_);
lean_dec_ref(v___x_743_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_skipIfNA___boxed(lean_object* v_x_744_, lean_object* v_goal_745_, lean_object* v_x_746_, lean_object* v_kp_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_res_758_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_skipIfNA(v_x_744_, v_goal_745_, v_x_746_, v_kp_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_x_746_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindStep(lean_object* v_t_775_){
_start:
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_776_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__1));
v___x_777_ = lean_box(2);
v___x_778_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__5));
v___x_779_ = lean_unsigned_to_nat(2u);
v___x_780_ = lean_mk_empty_array_with_capacity(v___x_779_);
v___x_781_ = lean_array_push(v___x_780_, v_t_775_);
v___x_782_ = lean_array_push(v___x_781_, v___x_778_);
v___x_783_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_783_, 0, v___x_777_);
lean_ctor_set(v___x_783_, 1, v___x_776_);
lean_ctor_set(v___x_783_, 2, v___x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_TGrindStep_getTactic(lean_object* v_x_784_){
_start:
{
lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_785_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__1));
lean_inc(v_x_784_);
v___x_786_ = l_Lean_Syntax_isOfKind(v_x_784_, v___x_785_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; 
lean_dec(v_x_784_);
v___x_787_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__5));
return v___x_787_;
}
else
{
lean_object* v___x_788_; lean_object* v_tac_789_; lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_788_ = lean_unsigned_to_nat(0u);
v_tac_789_ = l_Lean_Syntax_getArg(v_x_784_, v___x_788_);
v___x_790_ = lean_unsigned_to_nat(1u);
v___x_791_ = l_Lean_Syntax_getArg(v_x_784_, v___x_790_);
lean_dec(v_x_784_);
v___x_792_ = l_Lean_Syntax_isNone(v___x_791_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; uint8_t v___x_794_; 
v___x_793_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_791_);
v___x_794_ = l_Lean_Syntax_matchesNull(v___x_791_, v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; 
lean_dec(v___x_791_);
lean_dec(v_tac_789_);
v___x_795_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__5));
return v___x_795_;
}
else
{
lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_796_ = l_Lean_Syntax_getArg(v___x_791_, v___x_790_);
lean_dec(v___x_791_);
v___x_797_ = l_Lean_Syntax_matchesNull(v___x_796_, v___x_790_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; 
lean_dec(v_tac_789_);
v___x_798_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__5));
return v___x_798_;
}
else
{
return v_tac_789_;
}
}
}
else
{
lean_dec(v___x_791_);
return v_tac_789_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_mkGrindSeq_spec__0(lean_object* v_a_799_, lean_object* v_a_800_){
_start:
{
if (!lean_is_scalar(v_a_799_))
{
lean_object* v_head_802_; lean_object* v_tail_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_812_; 
v_head_802_ = lean_ctor_get(v_a_799_, 0);
v_tail_803_ = lean_ctor_get(v_a_799_, 1);
v_isSharedCheck_812_ = !lean_is_exclusive(v_a_799_);
if (v_isSharedCheck_812_ == 0)
{
v___x_805_ = v_a_799_;
v_isShared_806_ = v_isSharedCheck_812_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_tail_803_);
lean_inc(v_head_802_);
lean_dec(v_a_799_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_812_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_809_; 
v___x_807_ = l_Lean_Meta_Grind_Action_mkGrindStep(v_head_802_);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 1, v_a_800_);
lean_ctor_set(v___x_805_, 0, v___x_807_);
v___x_809_ = v___x_805_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_807_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_a_800_);
v___x_809_ = v_reuseFailAlloc_811_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
v_a_799_ = v_tail_803_;
v_a_800_ = v___x_809_;
goto _start;
}
}
}
else
{
lean_object* v___x_801_; 
v___x_801_ = l_List_reverse___redArg(v_a_800_);
return v___x_801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindSeq(lean_object* v_s_833_){
_start:
{
lean_object* v___x_834_; lean_object* v_s_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v_s_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_834_ = lean_box(0);
v_s_835_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_mkGrindSeq_spec__0(v_s_833_, v___x_834_);
v___x_836_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindStep___closed__4));
v___x_837_ = lean_box(2);
v___x_838_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__1));
v_s_839_ = l_List_intersperseTR___redArg(v___x_838_, v_s_835_);
v___x_840_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3));
v___x_841_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5));
v___x_842_ = lean_array_mk(v_s_839_);
v___x_843_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_843_, 0, v___x_837_);
lean_ctor_set(v___x_843_, 1, v___x_836_);
lean_ctor_set(v___x_843_, 2, v___x_842_);
v___x_844_ = lean_unsigned_to_nat(1u);
v___x_845_ = lean_mk_empty_array_with_capacity(v___x_844_);
lean_inc_ref(v___x_845_);
v___x_846_ = lean_array_push(v___x_845_, v___x_843_);
v___x_847_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_847_, 0, v___x_837_);
lean_ctor_set(v___x_847_, 1, v___x_841_);
lean_ctor_set(v___x_847_, 2, v___x_846_);
v___x_848_ = lean_array_push(v___x_845_, v___x_847_);
v___x_849_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_849_, 0, v___x_837_);
lean_ctor_set(v___x_849_, 1, v___x_840_);
lean_ctor_set(v___x_849_, 2, v___x_848_);
return v___x_849_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0(lean_object* v_x_850_, lean_object* v_x_851_){
_start:
{
if (!lean_is_scalar(v_x_850_))
{
if (!lean_is_scalar(v_x_851_))
{
lean_object* v_head_855_; lean_object* v_tail_856_; lean_object* v_head_857_; lean_object* v_tail_858_; uint8_t v___x_859_; 
v_head_855_ = lean_ctor_get(v_x_850_, 0);
v_tail_856_ = lean_ctor_get(v_x_850_, 1);
v_head_857_ = lean_ctor_get(v_x_851_, 0);
v_tail_858_ = lean_ctor_get(v_x_851_, 1);
v___x_859_ = l_Lean_Syntax_structEq(v_head_855_, v_head_857_);
if (v___x_859_ == 0)
{
return v___x_859_;
}
else
{
v_x_850_ = v_tail_856_;
v_x_851_ = v_tail_858_;
goto _start;
}
}
else
{
uint8_t v___x_854_; 
v___x_854_ = 0;
return v___x_854_;
}
}
else
{
if (!lean_is_scalar(v_x_851_))
{
uint8_t v___x_853_; 
v___x_853_ = 0;
return v___x_853_;
}
else
{
uint8_t v___x_852_; 
v___x_852_ = 1;
return v___x_852_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0___boxed(lean_object* v_x_861_, lean_object* v_x_862_){
_start:
{
uint8_t v_res_863_; lean_object* v_r_864_; 
v_res_863_ = l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0(v_x_861_, v_x_862_);
lean_dec(v_x_862_);
lean_dec(v_x_861_);
v_r_864_ = lean_box(v_res_863_);
return v_r_864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mkGrindNext___redArg(lean_object* v_s_880_, lean_object* v_a_881_){
_start:
{
lean_object* v_s_884_; lean_object* v_ref_885_; lean_object* v___x_894_; uint8_t v___x_895_; 
v___x_894_ = lean_box(0);
v___x_895_ = l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0(v_s_880_, v___x_894_);
if (v___x_895_ == 0)
{
lean_object* v_ref_896_; 
v_ref_896_ = lean_ctor_get(v_a_881_, 2);
v_s_884_ = v_s_880_;
v_ref_885_ = v_ref_896_;
goto v___jp_883_;
}
else
{
lean_object* v_ref_897_; uint8_t v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
lean_dec(v_s_880_);
v_ref_897_ = lean_ctor_get(v_a_881_, 2);
v___x_898_ = 0;
v___x_899_ = l_Lean_SourceInfo_fromRef(v_ref_897_, v___x_898_);
v___x_900_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__3));
v___x_901_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__4));
lean_inc(v___x_899_);
v___x_902_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_899_);
lean_ctor_set(v___x_902_, 1, v___x_900_);
v___x_903_ = l_Lean_Syntax_node1(v___x_899_, v___x_901_, v___x_902_);
v___x_904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
lean_ctor_set(v___x_904_, 1, v___x_894_);
v_s_884_ = v___x_904_;
v_ref_885_ = v_ref_897_;
goto v___jp_883_;
}
v___jp_883_:
{
lean_object* v_s_886_; uint8_t v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v_tag_893_; 
v_s_886_ = l_Lean_Meta_Grind_Action_mkGrindSeq(v_s_884_);
v___x_887_ = 0;
v___x_888_ = l_Lean_SourceInfo_fromRef(v_ref_885_, v___x_887_);
v___x_889_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1));
v___x_890_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__2));
lean_inc(v___x_888_);
v___x_891_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_888_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = l_Lean_Syntax_node2(v___x_888_, v___x_889_, v___x_891_, v_s_886_);
v_tag_893_ = 0;
struct lean_results_1 _res = {v___x_892_, v_tag_893_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___redArg___boxed(lean_object* v_s_905_, lean_object* v_a_906_, lean_object* v_a_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkGrindNext___redArg(v_s_905_, v_a_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec_ref(v_a_906_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mkGrindNext(lean_object* v_s_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
return l_Lean_Meta_Grind_Action_mkGrindNext___redArg(v_s_909_, v_a_910_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mkGrindNext___boxed(lean_object* v_s_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v_res_919_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkGrindNext(v_s_915_, v_a_916_, v_a_917_);
v_res_919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_919_, 0, _res.v0);
}
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
return v_res_919_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg(lean_object* v_s_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_s_940_; lean_object* v_ref_941_; lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_952_ = lean_box(0);
v___x_953_ = l_List_beq___at___00Lean_Meta_Grind_Action_mkGrindNext_spec__0(v_s_936_, v___x_952_);
if (v___x_953_ == 0)
{
lean_object* v_ref_954_; 
v_ref_954_ = lean_ctor_get(v_a_937_, 2);
v_s_940_ = v_s_936_;
v_ref_941_ = v_ref_954_;
goto v___jp_939_;
}
else
{
lean_object* v_ref_955_; uint8_t v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
lean_dec(v_s_936_);
v_ref_955_ = lean_ctor_get(v_a_937_, 2);
v___x_956_ = 0;
v___x_957_ = l_Lean_SourceInfo_fromRef(v_ref_955_, v___x_956_);
v___x_958_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__4));
v___x_959_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__5));
lean_inc(v___x_957_);
v___x_960_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_960_, 0, v___x_957_);
lean_ctor_set(v___x_960_, 1, v___x_958_);
v___x_961_ = l_Lean_Syntax_node1(v___x_957_, v___x_959_, v___x_960_);
v___x_962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_961_);
lean_ctor_set(v___x_962_, 1, v___x_952_);
v_s_940_ = v___x_962_;
v_ref_941_ = v_ref_955_;
goto v___jp_939_;
}
v___jp_939_:
{
lean_object* v_s_942_; uint8_t v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v_tag_951_; 
v_s_942_ = l_Lean_Meta_Grind_Action_mkGrindSeq(v_s_940_);
v___x_943_ = 0;
v___x_944_ = l_Lean_SourceInfo_fromRef(v_ref_941_, v___x_943_);
v___x_945_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__1));
v___x_946_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__2));
lean_inc_n(v___x_944_, 2);
v___x_947_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_944_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
v___x_948_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___closed__3));
v___x_949_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_949_, 0, v___x_944_);
lean_ctor_set(v___x_949_, 1, v___x_948_);
v___x_950_ = l_Lean_Syntax_node3(v___x_944_, v___x_945_, v___x_947_, v_s_942_, v___x_949_);
v_tag_951_ = 0;
struct lean_results_1 _res = {v___x_950_, v_tag_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg___boxed(lean_object* v_s_963_, lean_object* v_a_964_, lean_object* v_a_965_){
_start:
{
lean_object* v_res_966_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg(v_s_963_, v_a_964_);
v_res_966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_966_, 0, _res.v0);
}
lean_dec_ref(v_a_964_);
return v_res_966_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen(lean_object* v_s_967_, lean_object* v_a_968_, lean_object* v_a_969_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg(v_s_967_, v_a_968_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___boxed(lean_object* v_s_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen(v_s_973_, v_a_974_, v_a_975_);
v_res_977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_977_, 0, _res.v0);
}
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
return v_res_977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_group___redArg(lean_object* v_goal_978_, lean_object* v_kp_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_){
_start:
{
lean_object* v___x_990_; 
lean_inc(v_a_988_);
lean_inc_ref(v_a_987_);
lean_inc(v_a_986_);
lean_inc_ref(v_a_985_);
lean_inc(v_a_984_);
lean_inc_ref(v_a_983_);
lean_inc(v_a_982_);
lean_inc_ref(v_a_981_);
lean_inc(v_a_980_);
v___x_990_ = lean_apply_11(v_kp_979_, v_goal_978_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, lean_box(0));
if (lean_ptr_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; lean_object* v___y_992_; uint8_t v___y_993_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_a_991_);
lean_dec_ref_known(v___x_990_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_981_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
uint8_t v_trace_994_; 
v_trace_994_ = lean_ctor_get_uint8(v___y_992_, sizeof(void*)*19);
lean_dec(v___y_992_);
if (v_trace_994_ == 0)
{
uint8_t v_tag_995_; 
v_tag_995_ = 0;
struct lean_results_1 _res = {v_a_991_, v_tag_995_};
return _res;
}
else
{
if (lean_obj_tag(v_a_991_) == 0)
{
lean_object* v_seq_996_; 
v_seq_996_ = lean_ctor_get(v_a_991_, 0);
if (lean_obj_tag(v_seq_996_) == 0)
{
uint8_t v_tag_997_; 
v_tag_997_ = 0;
struct lean_results_1 _res = {v_a_991_, v_tag_997_};
return _res;
}
else
{
lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1009_; 
lean_inc(v_seq_996_);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_a_991_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; 
v_unused_1010_ = lean_ctor_get(v_a_991_, 0);
lean_dec(v_unused_1010_);
v___x_999_ = v_a_991_;
v_isShared_1000_ = v_isSharedCheck_1009_;
goto v_resetjp_998_;
}
else
{
lean_dec(v_a_991_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1009_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___y_1001_; uint8_t v___y_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1006_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkGrindNext___redArg(v_seq_996_, v_a_987_);
v___y_1001_ = _res.v0;
v___y_1002_ = _res.v1;
}
v___x_1003_ = lean_box(0);
v___x_1004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___y_1001_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 0, v___x_1004_);
v___x_1006_ = v___x_999_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
uint8_t v_tag_1007_; 
v_tag_1007_ = 0;
struct lean_results_1 _res = {v___x_1006_, v_tag_1007_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1011_; 
v_tag_1011_ = 0;
struct lean_results_1 _res = {v_a_991_, v_tag_1011_};
return _res;
}
}
}
else
{
uint8_t v_tag_1012_; 
lean_dec(v_a_991_);
v_tag_1012_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1012_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_990_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_990_);
lean_dec_ref(v___x_990_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_group___redArg___boxed(lean_object* v_goal_1013_, lean_object* v_kp_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
lean_object* v_res_1025_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_group___redArg(v_goal_1013_, v_kp_1014_, v_a_1015_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_a_1021_);
lean_dec_ref(v_a_1020_);
lean_dec(v_a_1019_);
lean_dec_ref(v_a_1018_);
lean_dec(v_a_1017_);
lean_dec_ref(v_a_1016_);
lean_dec(v_a_1015_);
return v_res_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_group(lean_object* v_goal_1026_, lean_object* v_x_1027_, lean_object* v_kp_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
return l_Lean_Meta_Grind_Action_group___redArg(v_goal_1026_, v_kp_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_group___boxed(lean_object* v_goal_1041_, lean_object* v_x_1042_, lean_object* v_kp_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_group(v_goal_1041_, v_x_1042_, v_kp_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
lean_dec(v_a_1048_);
lean_dec_ref(v_a_1047_);
lean_dec(v_a_1046_);
lean_dec_ref(v_a_1045_);
lean_dec(v_a_1044_);
lean_dec_ref(v_x_1042_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_ungroup_spec__0(lean_object* v_a_1055_, lean_object* v_a_1056_){
_start:
{
if (!lean_is_scalar(v_a_1055_))
{
lean_object* v_head_1058_; lean_object* v_tail_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1068_; 
v_head_1058_ = lean_ctor_get(v_a_1055_, 0);
v_tail_1059_ = lean_ctor_get(v_a_1055_, 1);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_a_1055_);
if (v_isSharedCheck_1068_ == 0)
{
v___x_1061_ = v_a_1055_;
v_isShared_1062_ = v_isSharedCheck_1068_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_tail_1059_);
lean_inc(v_head_1058_);
lean_dec(v_a_1055_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1068_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1063_; lean_object* v___x_1065_; 
v___x_1063_ = l_Lean_Meta_Grind_Action_TGrindStep_getTactic(v_head_1058_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 1, v_a_1056_);
lean_ctor_set(v___x_1061_, 0, v___x_1063_);
v___x_1065_ = v___x_1061_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v___x_1063_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v_a_1056_);
v___x_1065_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
v_a_1055_ = v_tail_1059_;
v_a_1056_ = v___x_1065_;
goto _start;
}
}
}
else
{
lean_object* v___x_1057_; 
v___x_1057_ = l_List_reverse___redArg(v_a_1056_);
return v___x_1057_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_ungroup___redArg(lean_object* v_goal_1076_, lean_object* v_kp_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_){
_start:
{
lean_object* v___x_1088_; 
lean_inc(v_a_1086_);
lean_inc_ref(v_a_1085_);
lean_inc(v_a_1084_);
lean_inc_ref(v_a_1083_);
lean_inc(v_a_1082_);
lean_inc_ref(v_a_1081_);
lean_inc(v_a_1080_);
lean_inc_ref(v_a_1079_);
lean_inc(v_a_1078_);
v___x_1088_ = lean_apply_11(v_kp_1077_, v_goal_1076_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, lean_box(0));
if (lean_ptr_tag(v___x_1088_) == 0)
{
lean_object* v_a_1089_; lean_object* v___y_1090_; uint8_t v___y_1091_; 
v_a_1089_ = lean_ctor_get(v___x_1088_, 0);
lean_inc(v_a_1089_);
lean_dec_ref_known(v___x_1088_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1079_);
v___y_1090_ = _res.v0;
v___y_1091_ = _res.v1;
}
if (v___y_1091_ == 0)
{
uint8_t v_trace_1092_; 
v_trace_1092_ = lean_ctor_get_uint8(v___y_1090_, sizeof(void*)*19);
lean_dec(v___y_1090_);
if (v_trace_1092_ == 0)
{
uint8_t v_tag_1093_; 
v_tag_1093_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1093_};
return _res;
}
else
{
if (lean_obj_tag(v_a_1089_) == 0)
{
lean_object* v_seq_1094_; 
v_seq_1094_ = lean_ctor_get(v_a_1089_, 0);
if (lean_obj_tag(v_seq_1094_) == 1)
{
lean_object* v_tail_1095_; 
v_tail_1095_ = lean_ctor_get(v_seq_1094_, 1);
if (lean_obj_tag(v_tail_1095_) == 0)
{
lean_object* v_head_1096_; lean_object* v___x_1097_; uint8_t v___x_1098_; 
v_head_1096_ = lean_ctor_get(v_seq_1094_, 0);
v___x_1097_ = ((lean_object*)(l_Lean_Meta_Grind_Action_ungroup___redArg___closed__1));
lean_inc(v_head_1096_);
v___x_1098_ = l_Lean_Syntax_isOfKind(v_head_1096_, v___x_1097_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindNext___redArg___closed__1));
lean_inc(v_head_1096_);
v___x_1100_ = l_Lean_Syntax_isOfKind(v_head_1096_, v___x_1099_);
if (v___x_1100_ == 0)
{
uint8_t v_tag_1101_; 
v_tag_1101_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1101_};
return _res;
}
else
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1102_ = lean_unsigned_to_nat(1u);
v___x_1103_ = l_Lean_Syntax_getArg(v_head_1096_, v___x_1102_);
v___x_1104_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3));
lean_inc(v___x_1103_);
v___x_1105_ = l_Lean_Syntax_isOfKind(v___x_1103_, v___x_1104_);
if (v___x_1105_ == 0)
{
uint8_t v_tag_1106_; 
lean_dec(v___x_1103_);
v_tag_1106_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1106_};
return _res;
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1107_ = lean_unsigned_to_nat(0u);
v___x_1108_ = l_Lean_Syntax_getArg(v___x_1103_, v___x_1107_);
lean_dec(v___x_1103_);
v___x_1109_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5));
lean_inc(v___x_1108_);
v___x_1110_ = l_Lean_Syntax_isOfKind(v___x_1108_, v___x_1109_);
if (v___x_1110_ == 0)
{
uint8_t v_tag_1111_; 
lean_dec(v___x_1108_);
v_tag_1111_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1111_};
return _res;
}
else
{
lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1124_; 
lean_inc(v_tail_1095_);
v_isSharedCheck_1124_ = !lean_is_exclusive(v_a_1089_);
if (v_isSharedCheck_1124_ == 0)
{
lean_object* v_unused_1125_; 
v_unused_1125_ = lean_ctor_get(v_a_1089_, 0);
lean_dec(v_unused_1125_);
v___x_1113_ = v_a_1089_;
v_isShared_1114_ = v_isSharedCheck_1124_;
goto v_resetjp_1112_;
}
else
{
lean_dec(v_a_1089_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1124_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1121_; 
v___x_1115_ = l_Lean_Syntax_getArg(v___x_1108_, v___x_1107_);
lean_dec(v___x_1108_);
v___x_1116_ = l_Lean_Syntax_getArgs(v___x_1115_);
lean_dec(v___x_1115_);
v___x_1117_ = l_Lean_Syntax_TSepArray_getElems___redArg(v___x_1116_);
lean_dec_ref(v___x_1116_);
v___x_1118_ = lean_array_to_list(v___x_1117_);
v___x_1119_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_ungroup_spec__0(v___x_1118_, v_tail_1095_);
if (v_isShared_1114_ == 0)
{
lean_ctor_set(v___x_1113_, 0, v___x_1119_);
v___x_1121_ = v___x_1113_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v___x_1119_);
v___x_1121_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
uint8_t v_tag_1122_; 
v_tag_1122_ = 0;
struct lean_results_1 _res = {v___x_1121_, v_tag_1122_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1126_ = lean_unsigned_to_nat(0u);
v___x_1127_ = lean_unsigned_to_nat(1u);
v___x_1128_ = l_Lean_Syntax_getArg(v_head_1096_, v___x_1127_);
v___x_1129_ = l_Lean_Syntax_matchesNull(v___x_1128_, v___x_1126_);
if (v___x_1129_ == 0)
{
uint8_t v_tag_1130_; 
v_tag_1130_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1130_};
return _res;
}
else
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; 
v___x_1131_ = lean_unsigned_to_nat(3u);
v___x_1132_ = l_Lean_Syntax_getArg(v_head_1096_, v___x_1131_);
v___x_1133_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__3));
lean_inc(v___x_1132_);
v___x_1134_ = l_Lean_Syntax_isOfKind(v___x_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
uint8_t v_tag_1135_; 
lean_dec(v___x_1132_);
v_tag_1135_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1135_};
return _res;
}
else
{
lean_object* v___x_1136_; lean_object* v___x_1137_; uint8_t v___x_1138_; 
v___x_1136_ = l_Lean_Syntax_getArg(v___x_1132_, v___x_1126_);
lean_dec(v___x_1132_);
v___x_1137_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mkGrindSeq___closed__5));
lean_inc(v___x_1136_);
v___x_1138_ = l_Lean_Syntax_isOfKind(v___x_1136_, v___x_1137_);
if (v___x_1138_ == 0)
{
uint8_t v_tag_1139_; 
lean_dec(v___x_1136_);
v_tag_1139_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1139_};
return _res;
}
else
{
lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1152_; 
lean_inc(v_tail_1095_);
v_isSharedCheck_1152_ = !lean_is_exclusive(v_a_1089_);
if (v_isSharedCheck_1152_ == 0)
{
lean_object* v_unused_1153_; 
v_unused_1153_ = lean_ctor_get(v_a_1089_, 0);
lean_dec(v_unused_1153_);
v___x_1141_ = v_a_1089_;
v_isShared_1142_ = v_isSharedCheck_1152_;
goto v_resetjp_1140_;
}
else
{
lean_dec(v_a_1089_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1152_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v___x_1143_ = l_Lean_Syntax_getArg(v___x_1136_, v___x_1126_);
lean_dec(v___x_1136_);
v___x_1144_ = l_Lean_Syntax_getArgs(v___x_1143_);
lean_dec(v___x_1143_);
v___x_1145_ = l_Lean_Syntax_TSepArray_getElems___redArg(v___x_1144_);
lean_dec_ref(v___x_1144_);
v___x_1146_ = lean_array_to_list(v___x_1145_);
v___x_1147_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_ungroup_spec__0(v___x_1146_, v_tail_1095_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 0, v___x_1147_);
v___x_1149_ = v___x_1141_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1147_);
v___x_1149_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
uint8_t v_tag_1150_; 
v_tag_1150_ = 0;
struct lean_results_1 _res = {v___x_1149_, v_tag_1150_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1154_; 
v_tag_1154_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1154_};
return _res;
}
}
else
{
uint8_t v_tag_1155_; 
v_tag_1155_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1155_};
return _res;
}
}
else
{
uint8_t v_tag_1156_; 
v_tag_1156_ = 0;
struct lean_results_1 _res = {v_a_1089_, v_tag_1156_};
return _res;
}
}
}
else
{
uint8_t v_tag_1157_; 
lean_dec(v_a_1089_);
v_tag_1157_ = 1;
struct lean_results_1 _res = {v___y_1090_, v_tag_1157_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1088_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1088_);
lean_dec_ref(v___x_1088_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_ungroup___redArg___boxed(lean_object* v_goal_1158_, lean_object* v_kp_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_ungroup___redArg(v_goal_1158_, v_kp_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
lean_dec(v_a_1168_);
lean_dec_ref(v_a_1167_);
lean_dec(v_a_1166_);
lean_dec_ref(v_a_1165_);
lean_dec(v_a_1164_);
lean_dec_ref(v_a_1163_);
lean_dec(v_a_1162_);
lean_dec_ref(v_a_1161_);
lean_dec(v_a_1160_);
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_ungroup(lean_object* v_goal_1171_, lean_object* v_x_1172_, lean_object* v_kp_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_){
_start:
{
return l_Lean_Meta_Grind_Action_ungroup___redArg(v_goal_1171_, v_kp_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_ungroup___boxed(lean_object* v_goal_1186_, lean_object* v_x_1187_, lean_object* v_kp_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v_res_1199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_ungroup(v_goal_1186_, v_x_1187_, v_kp_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v_res_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1199_, 0, _res.v0);
}
lean_dec(v_a_1197_);
lean_dec_ref(v_a_1196_);
lean_dec(v_a_1195_);
lean_dec_ref(v_a_1194_);
lean_dec(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec(v_a_1189_);
lean_dec_ref(v_x_1187_);
return v_res_1199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_concatTactic(lean_object* v_r_1200_, lean_object* v_mk_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_){
_start:
{
lean_object* v___y_1212_; uint8_t v___y_1213_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1203_);
v___y_1212_ = _res.v0;
v___y_1213_ = _res.v1;
}
if (v___y_1213_ == 0)
{
uint8_t v_trace_1214_; 
v_trace_1214_ = lean_ctor_get_uint8(v___y_1212_, sizeof(void*)*19);
lean_dec(v___y_1212_);
if (v_trace_1214_ == 0)
{
uint8_t v_tag_1215_; 
lean_dec_ref(v_mk_1201_);
v_tag_1215_ = 0;
struct lean_results_1 _res = {v_r_1200_, v_tag_1215_};
return _res;
}
else
{
if (lean_ptr_tag(v_r_1200_) == 0)
{
lean_object* v_seq_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1229_; 
v_seq_1216_ = lean_ctor_get(v_r_1200_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v_r_1200_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1218_ = v_r_1200_;
v_isShared_1219_ = v_isSharedCheck_1229_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_seq_1216_);
lean_dec(v_r_1200_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1229_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1220_; 
lean_inc(v_a_1210_);
lean_inc_ref(v_a_1209_);
lean_inc(v_a_1208_);
lean_inc_ref(v_a_1207_);
lean_inc(v_a_1206_);
lean_inc_ref(v_a_1205_);
lean_inc(v_a_1204_);
lean_inc_ref(v_a_1203_);
lean_inc(v_a_1202_);
v___x_1220_ = lean_apply_10(v_mk_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, lean_box(0));
if (lean_ptr_tag(v___x_1220_) == 0)
{
lean_object* v_a_1221_; lean_object* v___x_1222_; lean_object* v___x_1224_; 
v_a_1221_ = lean_ctor_get(v___x_1220_, 0);
lean_inc(v_a_1221_);
lean_dec_ref_known(v___x_1220_, 1);
v___x_1222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1222_, 0, v_a_1221_);
lean_ctor_set(v___x_1222_, 1, v_seq_1216_);
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1222_);
v___x_1224_ = v___x_1218_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v___x_1222_);
v___x_1224_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
uint8_t v_tag_1225_; 
v_tag_1225_ = 0;
struct lean_results_1 _res = {v___x_1224_, v_tag_1225_};
return _res;
}
}
else
{
lean_object* v_a_1227_; uint8_t v_tag_1228_; 
lean_del_object(v___x_1218_);
lean_dec(v_seq_1216_);
v_a_1227_ = lean_ctor_get(v___x_1220_, 0);
lean_inc(v_a_1227_);
lean_dec_ref_known(v___x_1220_, 1);
v_tag_1228_ = 1;
struct lean_results_1 _res = {v_a_1227_, v_tag_1228_};
return _res;
}
}
}
else
{
uint8_t v_tag_1230_; 
lean_dec_ref(v_mk_1201_);
v_tag_1230_ = 0;
struct lean_results_1 _res = {v_r_1200_, v_tag_1230_};
return _res;
}
}
}
else
{
uint8_t v_tag_1231_; 
lean_dec_ref(v_mk_1201_);
lean_dec_ref(v_r_1200_);
v_tag_1231_ = 1;
struct lean_results_1 _res = {v___y_1212_, v_tag_1231_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_concatTactic___boxed(lean_object* v_r_1232_, lean_object* v_mk_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v_res_1244_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_concatTactic(v_r_1232_, v_mk_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
v_res_1244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1244_, 0, _res.v0);
}
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec(v_a_1240_);
lean_dec_ref(v_a_1239_);
lean_dec(v_a_1238_);
lean_dec_ref(v_a_1237_);
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
lean_dec(v_a_1234_);
return v_res_1244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_closeWith(lean_object* v_mk_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_){
_start:
{
lean_object* v___y_1256_; uint8_t v___y_1257_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1247_);
v___y_1256_ = _res.v0;
v___y_1257_ = _res.v1;
}
if (v___y_1257_ == 0)
{
uint8_t v_trace_1258_; 
v_trace_1258_ = lean_ctor_get_uint8(v___y_1256_, sizeof(void*)*19);
lean_dec(v___y_1256_);
if (v_trace_1258_ == 0)
{
lean_object* v___x_1259_; uint8_t v_tag_1260_; 
lean_dec_ref(v_mk_1245_);
v___x_1259_ = ((lean_object*)(l_Lean_Meta_Grind_Action_done___redArg___closed__0));
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___x_1259_, v_tag_1260_};
return _res;
}
else
{
lean_object* v___x_1261_; 
lean_inc(v_a_1254_);
lean_inc_ref(v_a_1253_);
lean_inc(v_a_1252_);
lean_inc_ref(v_a_1251_);
lean_inc(v_a_1250_);
lean_inc_ref(v_a_1249_);
lean_inc(v_a_1248_);
lean_inc_ref(v_a_1247_);
lean_inc(v_a_1246_);
v___x_1261_ = lean_apply_10(v_mk_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, lean_box(0));
if (lean_ptr_tag(v___x_1261_) == 0)
{
lean_object* v_a_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1272_; 
v_a_1262_ = lean_ctor_get(v___x_1261_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1264_ = v___x_1261_;
v_isShared_1265_ = v_isSharedCheck_1272_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_a_1262_);
lean_dec(v___x_1261_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1272_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1269_; 
v___x_1266_ = lean_box(0);
v___x_1267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1267_, 0, v_a_1262_);
lean_ctor_set(v___x_1267_, 1, v___x_1266_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 0, v___x_1267_);
v___x_1269_ = v___x_1264_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
uint8_t v_tag_1270_; 
v_tag_1270_ = 0;
struct lean_results_1 _res = {v___x_1269_, v_tag_1270_};
return _res;
}
}
}
else
{
lean_object* v_a_1273_; uint8_t v_tag_1274_; 
v_a_1273_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_a_1273_);
lean_dec_ref_known(v___x_1261_, 1);
v_tag_1274_ = 1;
struct lean_results_1 _res = {v_a_1273_, v_tag_1274_};
return _res;
}
}
}
else
{
uint8_t v_tag_1275_; 
lean_dec_ref(v_mk_1245_);
v_tag_1275_ = 1;
struct lean_results_1 _res = {v___y_1256_, v_tag_1275_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_closeWith___boxed(lean_object* v_mk_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_){
_start:
{
lean_object* v_res_1287_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_closeWith(v_mk_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec(v_a_1285_);
lean_dec_ref(v_a_1284_);
lean_dec(v_a_1283_);
lean_dec_ref(v_a_1282_);
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
lean_dec(v_a_1279_);
lean_dec_ref(v_a_1278_);
lean_dec(v_a_1277_);
return v_res_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_){
_start:
{
lean_object* v___y_1293_; uint8_t v___y_1294_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1288_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
uint8_t v_trace_1295_; 
v_trace_1295_ = lean_ctor_get_uint8(v___y_1293_, sizeof(void*)*19);
lean_dec(v___y_1293_);
if (v_trace_1295_ == 0)
{
lean_object* v___x_1296_; uint8_t v_tag_1297_; 
v___x_1296_ = lean_box(0);
v_tag_1297_ = 0;
struct lean_results_1 _res = {v___x_1296_, v_tag_1297_};
return _res;
}
else
{
lean_object* v___y_1298_; uint8_t v___y_1299_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_saveState___redArg(v_a_1289_, v_a_1290_, v_a_1291_);
v___y_1298_ = _res.v0;
v___y_1299_ = _res.v1;
}
if (v___y_1299_ == 0)
{
lean_object* v___x_1300_; uint8_t v_tag_1301_; 
v___x_1300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1300_, 0, v___y_1298_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v___x_1300_, v_tag_1301_};
return _res;
}
else
{
uint8_t v_tag_1302_; 
v_tag_1302_ = 1;
struct lean_results_1 _res = {v___y_1298_, v_tag_1302_};
return _res;
}
}
}
else
{
uint8_t v_tag_1303_; 
v_tag_1303_ = 1;
struct lean_results_1 _res = {v___y_1293_, v_tag_1303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg___boxed(lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_){
_start:
{
lean_object* v_res_1309_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_);
v_res_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1309_, 0, _res.v0);
}
lean_dec(v_a_1307_);
lean_dec(v_a_1306_);
lean_dec(v_a_1305_);
lean_dec_ref(v_a_1304_);
return v_res_1309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_saveStateIfTracing(lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
return l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v_a_1311_, v_a_1312_, v_a_1316_, v_a_1318_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_saveStateIfTracing___boxed(lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_){
_start:
{
lean_object* v_res_1332_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing(v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_);
v_res_1332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1332_, 0, _res.v0);
}
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
lean_dec(v_a_1322_);
return v_res_1332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg(lean_object* v_x_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
lean_object* v___y_1344_; uint8_t v___y_1345_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_saveState___redArg(v___y_1336_, v___y_1340_, v___y_1342_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
lean_object* v_r_1346_; 
lean_inc(v___y_1342_);
lean_inc_ref(v___y_1341_);
lean_inc(v___y_1340_);
lean_inc_ref(v___y_1339_);
lean_inc(v___y_1338_);
lean_inc_ref(v___y_1337_);
lean_inc(v___y_1336_);
lean_inc_ref(v___y_1335_);
lean_inc(v___y_1334_);
v_r_1346_ = lean_apply_10(v_x_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, lean_box(0));
if (lean_ptr_tag(v_r_1346_) == 0)
{
lean_object* v_a_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v_a_1347_ = lean_ctor_get(v_r_1346_, 0);
lean_inc(v_a_1347_);
lean_dec_ref_known(v_r_1346_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SavedState_restore___redArg(v___y_1344_, v___y_1336_, v___y_1340_, v___y_1342_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
uint8_t v_tag_1350_; 
lean_dec(v___y_1348_);
v_tag_1350_ = 0;
struct lean_results_1 _res = {v_a_1347_, v_tag_1350_};
return _res;
}
else
{
uint8_t v_tag_1351_; 
lean_dec(v_a_1347_);
v_tag_1351_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1351_};
return _res;
}
}
else
{
lean_object* v_a_1352_; lean_object* v___y_1353_; uint8_t v___y_1354_; 
v_a_1352_ = lean_ctor_get(v_r_1346_, 0);
lean_inc(v_a_1352_);
lean_dec_ref_known(v_r_1346_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SavedState_restore___redArg(v___y_1344_, v___y_1336_, v___y_1340_, v___y_1342_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
uint8_t v_tag_1355_; 
lean_dec(v___y_1353_);
v_tag_1355_ = 1;
struct lean_results_1 _res = {v_a_1352_, v_tag_1355_};
return _res;
}
else
{
uint8_t v_tag_1356_; 
lean_dec(v_a_1352_);
v_tag_1356_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1356_};
return _res;
}
}
}
else
{
uint8_t v_tag_1357_; 
lean_dec_ref(v_x_1333_);
v_tag_1357_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg___boxed(lean_object* v_x_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg(v_x_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
return v_res_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0(lean_object* v_00_u03b1_1370_, lean_object* v_x_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
return l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg(v_x_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___boxed(lean_object* v_00_u03b1_1384_, lean_object* v_x_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_res_1396_; 
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0(v_00_u03b1_1384_, v_x_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
v_res_1396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1396_, 0, _res.v0);
}
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
return v_res_1396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkSeqAt___lam__0(lean_object* v_val_1397_, lean_object* v_seq_1398_, lean_object* v_goal_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v___y_1410_; uint8_t v___y_1411_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SavedState_restore___redArg(v_val_1397_, v___y_1402_, v___y_1406_, v___y_1408_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
if (v___y_1411_ == 0)
{
lean_object* v___y_1412_; uint8_t v___y_1413_; lean_object* v_config_1414_; lean_object* v_simp_1415_; lean_object* v_simpMethods_1416_; lean_object* v_symSimpMethods_1417_; lean_object* v_symDSimpMethods_1418_; lean_object* v_identity_1419_; lean_object* v_activeSolvers_1420_; uint8_t v_filterFacts_1421_; lean_object* v_relevantSymbols_1422_; lean_object* v_anchorRefs_x3f_1423_; uint8_t v_anchors_1424_; uint8_t v_cheapCases_1425_; uint8_t v_reportMVarIssue_1426_; lean_object* v_splitSource_1427_; lean_object* v_ematchDiagSource_1428_; lean_object* v_symPrios_1429_; lean_object* v_extensions_1430_; uint8_t v_debug_1431_; uint8_t v_ematchDiag_1432_; uint8_t v_markInstances_1433_; uint8_t v_lax_1434_; uint8_t v_suggestions_1435_; uint8_t v_locals_1436_; lean_object* v_branches_1437_; lean_object* v_splits_1438_; lean_object* v_ematch_1439_; lean_object* v_gen_1440_; lean_object* v_genLocal_1441_; lean_object* v_instances_1442_; uint8_t v_matchEqs_1443_; uint8_t v_splitMatch_1444_; uint8_t v_splitIte_1445_; uint8_t v_splitIndPred_1446_; uint8_t v_splitImp_1447_; uint8_t v_filterFacts_1448_; lean_object* v_canonHeartbeats_1449_; uint8_t v_ext_1450_; uint8_t v_extAll_1451_; lean_object* v_extInstances_1452_; uint8_t v_etaStruct_1453_; uint8_t v_funext_1454_; uint8_t v_lookahead_1455_; uint8_t v_verbose_1456_; uint8_t v_clean_1457_; uint8_t v_qlia_1458_; uint8_t v_mbtc_1459_; uint8_t v_zetaDelta_1460_; uint8_t v_zeta_1461_; uint8_t v_distrib_1462_; lean_object* v_maxChar_1463_; uint8_t v_ring_1464_; lean_object* v_ringSteps_1465_; lean_object* v_ringMaxDegree_1466_; uint8_t v_linarith_1467_; uint8_t v_lia_1468_; lean_object* v_liaSteps_1469_; lean_object* v_liaReorders_1470_; lean_object* v_liaReorderCases_1471_; uint8_t v_hom_1472_; uint8_t v_ac_1473_; lean_object* v_acSteps_1474_; lean_object* v_exp_1475_; uint8_t v_abstractProof_1476_; uint8_t v_inj_1477_; uint8_t v_order_1478_; lean_object* v_min_1479_; lean_object* v_detailed_1480_; uint8_t v_useSorry_1481_; uint8_t v_revert_1482_; uint8_t v_funCC_1483_; uint8_t v_reducible_1484_; lean_object* v_maxSuggestions_1485_; uint8_t v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___y_1489_; uint8_t v___y_1490_; 
lean_dec(v___y_1410_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Action_0__Lean_Meta_Grind_Action_mkGrindParen___redArg(v_seq_1398_, v___y_1407_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
v_config_1414_ = lean_ctor_get(v___y_1401_, 4);
v_simp_1415_ = lean_ctor_get(v___y_1401_, 0);
v_simpMethods_1416_ = lean_ctor_get(v___y_1401_, 1);
v_symSimpMethods_1417_ = lean_ctor_get(v___y_1401_, 2);
v_symDSimpMethods_1418_ = lean_ctor_get(v___y_1401_, 3);
v_identity_1419_ = lean_ctor_get(v___y_1401_, 5);
v_activeSolvers_1420_ = lean_ctor_get(v___y_1401_, 6);
v_filterFacts_1421_ = lean_ctor_get_uint8(v___y_1401_, sizeof(void*)*13);
v_relevantSymbols_1422_ = lean_ctor_get(v___y_1401_, 7);
v_anchorRefs_x3f_1423_ = lean_ctor_get(v___y_1401_, 8);
v_anchors_1424_ = lean_ctor_get_uint8(v___y_1401_, sizeof(void*)*13 + 1);
v_cheapCases_1425_ = lean_ctor_get_uint8(v___y_1401_, sizeof(void*)*13 + 2);
v_reportMVarIssue_1426_ = lean_ctor_get_uint8(v___y_1401_, sizeof(void*)*13 + 3);
v_splitSource_1427_ = lean_ctor_get(v___y_1401_, 9);
v_ematchDiagSource_1428_ = lean_ctor_get(v___y_1401_, 10);
v_symPrios_1429_ = lean_ctor_get(v___y_1401_, 11);
v_extensions_1430_ = lean_ctor_get(v___y_1401_, 12);
v_debug_1431_ = lean_ctor_get_uint8(v___y_1401_, sizeof(void*)*13 + 4);
v_ematchDiag_1432_ = lean_ctor_get_uint8(v___y_1401_, sizeof(void*)*13 + 5);
v_markInstances_1433_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 1);
v_lax_1434_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 2);
v_suggestions_1435_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 3);
v_locals_1436_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 4);
v_branches_1437_ = lean_ctor_get(v_config_1414_, 0);
v_splits_1438_ = lean_ctor_get(v_config_1414_, 1);
v_ematch_1439_ = lean_ctor_get(v_config_1414_, 2);
v_gen_1440_ = lean_ctor_get(v_config_1414_, 3);
v_genLocal_1441_ = lean_ctor_get(v_config_1414_, 4);
v_instances_1442_ = lean_ctor_get(v_config_1414_, 5);
v_matchEqs_1443_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 5);
v_splitMatch_1444_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 6);
v_splitIte_1445_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 7);
v_splitIndPred_1446_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 8);
v_splitImp_1447_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 9);
v_filterFacts_1448_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 10);
v_canonHeartbeats_1449_ = lean_ctor_get(v_config_1414_, 6);
v_ext_1450_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 11);
v_extAll_1451_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 12);
v_extInstances_1452_ = lean_ctor_get(v_config_1414_, 7);
v_etaStruct_1453_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 13);
v_funext_1454_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 14);
v_lookahead_1455_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 15);
v_verbose_1456_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 16);
v_clean_1457_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 17);
v_qlia_1458_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 18);
v_mbtc_1459_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 19);
v_zetaDelta_1460_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 20);
v_zeta_1461_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 21);
v_distrib_1462_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 22);
v_maxChar_1463_ = lean_ctor_get(v_config_1414_, 8);
v_ring_1464_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 23);
v_ringSteps_1465_ = lean_ctor_get(v_config_1414_, 9);
v_ringMaxDegree_1466_ = lean_ctor_get(v_config_1414_, 10);
v_linarith_1467_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 24);
v_lia_1468_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 25);
v_liaSteps_1469_ = lean_ctor_get(v_config_1414_, 11);
v_liaReorders_1470_ = lean_ctor_get(v_config_1414_, 12);
v_liaReorderCases_1471_ = lean_ctor_get(v_config_1414_, 13);
v_hom_1472_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 26);
v_ac_1473_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 27);
v_acSteps_1474_ = lean_ctor_get(v_config_1414_, 14);
v_exp_1475_ = lean_ctor_get(v_config_1414_, 15);
v_abstractProof_1476_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 28);
v_inj_1477_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 29);
v_order_1478_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 30);
v_min_1479_ = lean_ctor_get(v_config_1414_, 16);
v_detailed_1480_ = lean_ctor_get(v_config_1414_, 17);
v_useSorry_1481_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 31);
v_revert_1482_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 32);
v_funCC_1483_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 33);
v_reducible_1484_ = lean_ctor_get_uint8(v_config_1414_, sizeof(void*)*19 + 34);
v_maxSuggestions_1485_ = lean_ctor_get(v_config_1414_, 18);
v___x_1486_ = 0;
lean_inc(v_maxSuggestions_1485_);
lean_inc(v_detailed_1480_);
lean_inc(v_min_1479_);
lean_inc(v_exp_1475_);
lean_inc(v_acSteps_1474_);
lean_inc(v_liaReorderCases_1471_);
lean_inc(v_liaReorders_1470_);
lean_inc(v_liaSteps_1469_);
lean_inc(v_ringMaxDegree_1466_);
lean_inc(v_ringSteps_1465_);
lean_inc(v_maxChar_1463_);
lean_inc(v_extInstances_1452_);
lean_inc(v_canonHeartbeats_1449_);
lean_inc(v_instances_1442_);
lean_inc(v_genLocal_1441_);
lean_inc(v_gen_1440_);
lean_inc(v_ematch_1439_);
lean_inc(v_splits_1438_);
lean_inc(v_branches_1437_);
v___x_1487_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_1487_, 0, v_branches_1437_);
lean_ctor_set(v___x_1487_, 1, v_splits_1438_);
lean_ctor_set(v___x_1487_, 2, v_ematch_1439_);
lean_ctor_set(v___x_1487_, 3, v_gen_1440_);
lean_ctor_set(v___x_1487_, 4, v_genLocal_1441_);
lean_ctor_set(v___x_1487_, 5, v_instances_1442_);
lean_ctor_set(v___x_1487_, 6, v_canonHeartbeats_1449_);
lean_ctor_set(v___x_1487_, 7, v_extInstances_1452_);
lean_ctor_set(v___x_1487_, 8, v_maxChar_1463_);
lean_ctor_set(v___x_1487_, 9, v_ringSteps_1465_);
lean_ctor_set(v___x_1487_, 10, v_ringMaxDegree_1466_);
lean_ctor_set(v___x_1487_, 11, v_liaSteps_1469_);
lean_ctor_set(v___x_1487_, 12, v_liaReorders_1470_);
lean_ctor_set(v___x_1487_, 13, v_liaReorderCases_1471_);
lean_ctor_set(v___x_1487_, 14, v_acSteps_1474_);
lean_ctor_set(v___x_1487_, 15, v_exp_1475_);
lean_ctor_set(v___x_1487_, 16, v_min_1479_);
lean_ctor_set(v___x_1487_, 17, v_detailed_1480_);
lean_ctor_set(v___x_1487_, 18, v_maxSuggestions_1485_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19, v___x_1486_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 1, v_markInstances_1433_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 2, v_lax_1434_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 3, v_suggestions_1435_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 4, v_locals_1436_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 5, v_matchEqs_1443_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 6, v_splitMatch_1444_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 7, v_splitIte_1445_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 8, v_splitIndPred_1446_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 9, v_splitImp_1447_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 10, v_filterFacts_1448_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 11, v_ext_1450_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 12, v_extAll_1451_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 13, v_etaStruct_1453_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 14, v_funext_1454_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 15, v_lookahead_1455_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 16, v_verbose_1456_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 17, v_clean_1457_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 18, v_qlia_1458_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 19, v_mbtc_1459_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 20, v_zetaDelta_1460_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 21, v_zeta_1461_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 22, v_distrib_1462_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 23, v_ring_1464_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 24, v_linarith_1467_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 25, v_lia_1468_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 26, v_hom_1472_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 27, v_ac_1473_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 28, v_abstractProof_1476_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 29, v_inj_1477_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 30, v_order_1478_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 31, v_useSorry_1481_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 32, v_revert_1482_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 33, v_funCC_1483_);
lean_ctor_set_uint8(v___x_1487_, sizeof(void*)*19 + 34, v_reducible_1484_);
lean_inc_ref(v_extensions_1430_);
lean_inc_ref(v_symPrios_1429_);
lean_inc(v_ematchDiagSource_1428_);
lean_inc(v_splitSource_1427_);
lean_inc(v_anchorRefs_x3f_1423_);
lean_inc(v_relevantSymbols_1422_);
lean_inc_ref(v_activeSolvers_1420_);
lean_inc(v_identity_1419_);
lean_inc_ref(v_symDSimpMethods_1418_);
lean_inc_ref(v_symSimpMethods_1417_);
lean_inc_ref(v_simpMethods_1416_);
lean_inc_ref(v_simp_1415_);
v___x_1488_ = lean_alloc_ctor(0, 13, 6);
lean_ctor_set(v___x_1488_, 0, v_simp_1415_);
lean_ctor_set(v___x_1488_, 1, v_simpMethods_1416_);
lean_ctor_set(v___x_1488_, 2, v_symSimpMethods_1417_);
lean_ctor_set(v___x_1488_, 3, v_symDSimpMethods_1418_);
lean_ctor_set(v___x_1488_, 4, v___x_1487_);
lean_ctor_set(v___x_1488_, 5, v_identity_1419_);
lean_ctor_set(v___x_1488_, 6, v_activeSolvers_1420_);
lean_ctor_set(v___x_1488_, 7, v_relevantSymbols_1422_);
lean_ctor_set(v___x_1488_, 8, v_anchorRefs_x3f_1423_);
lean_ctor_set(v___x_1488_, 9, v_splitSource_1427_);
lean_ctor_set(v___x_1488_, 10, v_ematchDiagSource_1428_);
lean_ctor_set(v___x_1488_, 11, v_symPrios_1429_);
lean_ctor_set(v___x_1488_, 12, v_extensions_1430_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*13, v_filterFacts_1421_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*13 + 1, v_anchors_1424_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*13 + 2, v_cheapCases_1425_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*13 + 3, v_reportMVarIssue_1426_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*13 + 4, v_debug_1431_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*13 + 5, v_ematchDiag_1432_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_evalTactic(v_goal_1399_, v___y_1412_, v___y_1400_, v___x_1488_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v___y_1489_ = _res.v0;
v___y_1490_ = _res.v1;
}
lean_dec_ref_known(v___x_1488_, 13);
if (v___y_1490_ == 0)
{
uint8_t v___x_1491_; uint8_t v_tag_1492_; lean_object* v___x_1493_; 
v___x_1491_ = l_List_isEmpty___redArg(v___y_1489_);
lean_dec(v___y_1489_);
v_tag_1492_ = 0;
v___x_1493_ = lean_box(v___x_1491_);
struct lean_results_1 _res = {v___x_1493_, v_tag_1492_};
return _res;
}
else
{
uint8_t v___x_1494_; 
v___x_1494_ = l_Lean_Exception_isInterrupt(v___y_1489_);
if (v___x_1494_ == 0)
{
uint8_t v___x_1495_; 
lean_inc(v___y_1489_);
v___x_1495_ = l_Lean_Exception_isRuntime(v___y_1489_);
if (v___x_1495_ == 0)
{
uint8_t v_tag_1496_; lean_object* v___x_1497_; 
lean_dec(v___y_1489_);
v_tag_1496_ = 0;
v___x_1497_ = lean_box(v___x_1495_);
struct lean_results_1 _res = {v___x_1497_, v_tag_1496_};
return _res;
}
else
{
uint8_t v_tag_1498_; 
v_tag_1498_ = 1;
struct lean_results_1 _res = {v___y_1489_, v_tag_1498_};
return _res;
}
}
else
{
uint8_t v_tag_1499_; 
v_tag_1499_ = 1;
struct lean_results_1 _res = {v___y_1489_, v_tag_1499_};
return _res;
}
}
}
else
{
uint8_t v_tag_1500_; 
lean_dec_ref(v_goal_1399_);
lean_dec(v_seq_1398_);
v_tag_1500_ = 1;
struct lean_results_1 _res = {v___y_1410_, v_tag_1500_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkSeqAt___lam__0___boxed(lean_object* v_val_1501_, lean_object* v_seq_1502_, lean_object* v_goal_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt___lam__0(v_val_1501_, v_seq_1502_, v_goal_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
return v_res_1514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkSeqAt(lean_object* v_s_x3f_1515_, lean_object* v_goal_1516_, lean_object* v_seq_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_){
_start:
{
if (lean_obj_tag(v_s_x3f_1515_) == 1)
{
lean_object* v_val_1528_; lean_object* v___f_1529_; 
v_val_1528_ = lean_ctor_get(v_s_x3f_1515_, 0);
lean_inc(v_val_1528_);
lean_dec_ref_known(v_s_x3f_1515_, 1);
v___f_1529_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_checkSeqAt___lam__0___boxed), 13, 3);
lean_closure_set(v___f_1529_, 0, v_val_1528_);
lean_closure_set(v___f_1529_, 1, v_seq_1517_);
lean_closure_set(v___f_1529_, 2, v_goal_1516_);
return l_Lean_withoutModifyingState___at___00Lean_Meta_Grind_Action_checkSeqAt_spec__0___redArg(v___f_1529_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_);
}
else
{
uint8_t v___x_1532_; uint8_t v_tag_1533_; lean_object* v___x_1534_; 
lean_dec(v_seq_1517_);
lean_dec_ref(v_goal_1516_);
lean_dec(v_s_x3f_1515_);
v___x_1532_ = 1;
v_tag_1533_ = 0;
v___x_1534_ = lean_box(v___x_1532_);
struct lean_results_1 _res = {v___x_1534_, v_tag_1533_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkSeqAt___boxed(lean_object* v_s_x3f_1535_, lean_object* v_goal_1536_, lean_object* v_seq_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt(v_s_x3f_1535_, v_goal_1536_, v_seq_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
lean_dec(v_a_1544_);
lean_dec_ref(v_a_1543_);
lean_dec(v_a_1542_);
lean_dec_ref(v_a_1541_);
lean_dec(v_a_1540_);
lean_dec_ref(v_a_1539_);
lean_dec(v_a_1538_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_recordIfNeeded(lean_object* v_s_x3f_1549_, lean_object* v_goal_1550_, lean_object* v_r_1551_, lean_object* v_mkTac_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_){
_start:
{
if (lean_ptr_tag(v_r_1551_) == 0)
{
lean_object* v_seq_1563_; lean_object* v___y_1564_; uint8_t v___y_1565_; 
v_seq_1563_ = lean_ctor_get(v_r_1551_, 0);
lean_inc(v_seq_1563_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt(v_s_x3f_1549_, v_goal_1550_, v_seq_1563_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_, v_a_1560_, v_a_1561_);
v___y_1564_ = _res.v0;
v___y_1565_ = _res.v1;
}
if (v___y_1565_ == 0)
{
uint8_t v___x_1566_; 
v___x_1566_ = lean_unbox(v___y_1564_);
lean_dec(v___y_1564_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1579_; 
lean_inc(v_seq_1563_);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_r_1551_);
if (v_isSharedCheck_1579_ == 0)
{
lean_object* v_unused_1580_; 
v_unused_1580_ = lean_ctor_get(v_r_1551_, 0);
lean_dec(v_unused_1580_);
v___x_1568_ = v_r_1551_;
v_isShared_1569_ = v_isSharedCheck_1579_;
goto v_resetjp_1567_;
}
else
{
lean_dec(v_r_1551_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1579_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; 
lean_inc(v_a_1561_);
lean_inc_ref(v_a_1560_);
lean_inc(v_a_1559_);
lean_inc_ref(v_a_1558_);
lean_inc(v_a_1557_);
lean_inc_ref(v_a_1556_);
lean_inc(v_a_1555_);
lean_inc_ref(v_a_1554_);
lean_inc(v_a_1553_);
v___x_1570_ = lean_apply_10(v_mkTac_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_, v_a_1560_, v_a_1561_, lean_box(0));
if (lean_ptr_tag(v___x_1570_) == 0)
{
lean_object* v_a_1571_; lean_object* v___x_1572_; lean_object* v___x_1574_; 
v_a_1571_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_a_1571_);
lean_dec_ref_known(v___x_1570_, 1);
v___x_1572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1572_, 0, v_a_1571_);
lean_ctor_set(v___x_1572_, 1, v_seq_1563_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 0, v___x_1572_);
v___x_1574_ = v___x_1568_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1572_);
v___x_1574_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
uint8_t v_tag_1575_; 
v_tag_1575_ = 0;
struct lean_results_1 _res = {v___x_1574_, v_tag_1575_};
return _res;
}
}
else
{
lean_object* v_a_1577_; uint8_t v_tag_1578_; 
lean_del_object(v___x_1568_);
lean_dec(v_seq_1563_);
v_a_1577_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_a_1577_);
lean_dec_ref_known(v___x_1570_, 1);
v_tag_1578_ = 1;
struct lean_results_1 _res = {v_a_1577_, v_tag_1578_};
return _res;
}
}
}
else
{
uint8_t v_tag_1581_; 
lean_dec_ref(v_mkTac_1552_);
v_tag_1581_ = 0;
struct lean_results_1 _res = {v_r_1551_, v_tag_1581_};
return _res;
}
}
else
{
uint8_t v_tag_1582_; 
lean_dec_ref_known(v_r_1551_, 1);
lean_dec_ref(v_mkTac_1552_);
v_tag_1582_ = 1;
struct lean_results_1 _res = {v___y_1564_, v_tag_1582_};
return _res;
}
}
else
{
uint8_t v_tag_1583_; 
lean_dec_ref(v_mkTac_1552_);
lean_dec_ref(v_goal_1550_);
lean_dec(v_s_x3f_1549_);
v_tag_1583_ = 0;
struct lean_results_1 _res = {v_r_1551_, v_tag_1583_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_recordIfNeeded___boxed(lean_object* v_s_x3f_1584_, lean_object* v_goal_1585_, lean_object* v_r_1586_, lean_object* v_mkTac_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_){
_start:
{
lean_object* v_res_1598_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_recordIfNeeded(v_s_x3f_1584_, v_goal_1585_, v_r_1586_, v_mkTac_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_, v_a_1596_);
v_res_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1598_, 0, _res.v0);
}
lean_dec(v_a_1596_);
lean_dec_ref(v_a_1595_);
lean_dec(v_a_1594_);
lean_dec_ref(v_a_1593_);
lean_dec(v_a_1592_);
lean_dec_ref(v_a_1591_);
lean_dec(v_a_1590_);
lean_dec_ref(v_a_1589_);
lean_dec(v_a_1588_);
return v_res_1598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___lam__0(lean_object* v_x_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v___x_1610_; 
lean_inc(v___y_1604_);
lean_inc_ref(v___y_1603_);
lean_inc(v___y_1602_);
lean_inc_ref(v___y_1601_);
lean_inc(v___y_1600_);
v___x_1610_ = lean_apply_10(v_x_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1610_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1610_);
lean_dec_ref(v___x_1610_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___lam__0___boxed(lean_object* v_x_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
lean_object* v_res_1622_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___lam__0(v_x_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
return v_res_1622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(lean_object* v_mvarId_1623_, lean_object* v_x_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
lean_object* v___f_1635_; lean_object* v___y_1636_; uint8_t v___y_1637_; 
lean_inc(v___y_1629_);
lean_inc_ref(v___y_1628_);
lean_inc(v___y_1627_);
lean_inc_ref(v___y_1626_);
lean_inc(v___y_1625_);
v___f_1635_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1635_, 0, v_x_1624_);
lean_closure_set(v___f_1635_, 1, v___y_1625_);
lean_closure_set(v___f_1635_, 2, v___y_1626_);
lean_closure_set(v___f_1635_, 3, v___y_1627_);
lean_closure_set(v___f_1635_, 4, v___y_1628_);
lean_closure_set(v___f_1635_, 5, v___y_1629_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1623_, v___f_1635_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_);
v___y_1636_ = _res.v0;
v___y_1637_ = _res.v1;
}
if (v___y_1637_ == 0)
{
struct lean_results_1 _res = {v___y_1636_, v___y_1637_};
return _res;
}
else
{
uint8_t v_tag_1638_; 
v_tag_1638_ = 1;
struct lean_results_1 _res = {v___y_1636_, v_tag_1638_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg___boxed(lean_object* v_mvarId_1639_, lean_object* v_x_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_){
_start:
{
lean_object* v_res_1651_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(v_mvarId_1639_, v_x_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
v_res_1651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1651_, 0, _res.v0);
}
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
return v_res_1651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0(lean_object* v_00_u03b1_1652_, lean_object* v_mvarId_1653_, lean_object* v_x_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(v_mvarId_1653_, v_x_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___boxed(lean_object* v_00_u03b1_1667_, lean_object* v_mvarId_1668_, lean_object* v_x_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
lean_object* v_res_1680_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0(v_00_u03b1_1667_, v_mvarId_1668_, v_x_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_);
v_res_1680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1680_, 0, _res.v0);
}
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
lean_dec(v___y_1670_);
return v_res_1680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_terminalAction___lam__0(lean_object* v_goal_1681_, lean_object* v_check_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = lean_st_mk_ref(v_goal_1681_);
lean_inc(v___x_1693_);
v___x_1694_ = lean_apply_11(v_check_1682_, v___x_1693_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, lean_box(0));
if (lean_ptr_tag(v___x_1694_) == 0)
{
lean_object* v_a_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v_tag_1698_; 
v_a_1695_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1694_, 1);
v___x_1696_ = lean_st_ref_get(v___x_1693_);
lean_dec(v___x_1693_);
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_a_1695_);
lean_ctor_set(v___x_1697_, 1, v___x_1696_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1697_, v_tag_1698_};
return _res;
}
else
{
lean_object* v_a_1699_; uint8_t v_tag_1700_; 
lean_dec(v___x_1693_);
v_a_1699_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1699_);
lean_dec_ref_known(v___x_1694_, 1);
v_tag_1700_ = 1;
struct lean_results_1 _res = {v_a_1699_, v_tag_1700_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_terminalAction___lam__0___boxed(lean_object* v_goal_1701_, lean_object* v_check_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v_res_1713_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_terminalAction___lam__0(v_goal_1701_, v_check_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_);
v_res_1713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1713_, 0, _res.v0);
}
return v_res_1713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_terminalAction(lean_object* v_check_1714_, lean_object* v_mkTac_1715_, lean_object* v_goal_1716_, lean_object* v_kna_1717_, lean_object* v_kp_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v___f_1729_; lean_object* v___y_1730_; uint8_t v___y_1731_; 
lean_inc_ref(v_goal_1716_);
v___f_1729_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_terminalAction___lam__0___boxed), 12, 2);
lean_closure_set(v___f_1729_, 0, v_goal_1716_);
lean_closure_set(v___f_1729_, 1, v_check_1714_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v_a_1720_, v_a_1721_, v_a_1725_, v_a_1727_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v_mvarId_1732_; lean_object* v___y_1733_; uint8_t v___y_1734_; 
v_mvarId_1732_ = lean_ctor_get(v_goal_1716_, 1);
lean_inc(v_mvarId_1732_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(v_mvarId_1732_, v___f_1729_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
if (v___y_1734_ == 0)
{
lean_object* v_fst_1735_; uint8_t v___x_1736_; 
v_fst_1735_ = lean_ctor_get(v___y_1733_, 0);
v___x_1736_ = lean_unbox(v_fst_1735_);
if (v___x_1736_ == 0)
{
lean_object* v_snd_1737_; lean_object* v___x_1738_; 
lean_dec(v___y_1730_);
lean_dec_ref(v_kp_1718_);
lean_dec_ref(v_goal_1716_);
lean_dec_ref(v_mkTac_1715_);
v_snd_1737_ = lean_ctor_get(v___y_1733_, 1);
lean_inc(v_snd_1737_);
lean_dec(v___y_1733_);
lean_inc(v_a_1727_);
lean_inc_ref(v_a_1726_);
lean_inc(v_a_1725_);
lean_inc_ref(v_a_1724_);
lean_inc(v_a_1723_);
lean_inc_ref(v_a_1722_);
lean_inc(v_a_1721_);
lean_inc_ref(v_a_1720_);
lean_inc(v_a_1719_);
v___x_1738_ = lean_apply_11(v_kna_1717_, v_snd_1737_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1738_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1738_);
lean_dec_ref(v___x_1738_);
return _res;
}
else
{
lean_object* v_snd_1739_; lean_object* v_toGoalState_1740_; uint8_t v_inconsistent_1741_; 
lean_dec_ref(v_kna_1717_);
v_snd_1739_ = lean_ctor_get(v___y_1733_, 1);
lean_inc(v_snd_1739_);
lean_dec(v___y_1733_);
v_toGoalState_1740_ = lean_ctor_get(v_snd_1739_, 0);
v_inconsistent_1741_ = lean_ctor_get_uint8(v_toGoalState_1740_, sizeof(void*)*22 + 8);
if (v_inconsistent_1741_ == 0)
{
lean_object* v___y_1742_; uint8_t v___y_1743_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1720_);
v___y_1742_ = _res.v0;
v___y_1743_ = _res.v1;
}
if (v___y_1743_ == 0)
{
uint8_t v_trace_1744_; 
v_trace_1744_ = lean_ctor_get_uint8(v___y_1742_, sizeof(void*)*19);
lean_dec(v___y_1742_);
if (v_trace_1744_ == 0)
{
lean_object* v___x_1745_; 
lean_dec(v___y_1730_);
lean_dec_ref(v_goal_1716_);
lean_dec_ref(v_mkTac_1715_);
lean_inc(v_a_1727_);
lean_inc_ref(v_a_1726_);
lean_inc(v_a_1725_);
lean_inc_ref(v_a_1724_);
lean_inc(v_a_1723_);
lean_inc_ref(v_a_1722_);
lean_inc(v_a_1721_);
lean_inc_ref(v_a_1720_);
lean_inc(v_a_1719_);
v___x_1745_ = lean_apply_11(v_kp_1718_, v_snd_1739_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1745_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1745_);
lean_dec_ref(v___x_1745_);
return _res;
}
else
{
lean_object* v___x_1746_; 
lean_inc(v_a_1727_);
lean_inc_ref(v_a_1726_);
lean_inc(v_a_1725_);
lean_inc_ref(v_a_1724_);
lean_inc(v_a_1723_);
lean_inc_ref(v_a_1722_);
lean_inc(v_a_1721_);
lean_inc_ref(v_a_1720_);
lean_inc(v_a_1719_);
v___x_1746_ = lean_apply_11(v_kp_1718_, v_snd_1739_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, lean_box(0));
if (lean_ptr_tag(v___x_1746_) == 0)
{
lean_object* v_a_1747_; 
v_a_1747_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_a_1747_);
lean_dec_ref_known(v___x_1746_, 1);
return l_Lean_Meta_Grind_Action_recordIfNeeded(v___y_1730_, v_goal_1716_, v_a_1747_, v_mkTac_1715_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
}
else
{
lean_dec(v___y_1730_);
lean_dec_ref(v_goal_1716_);
lean_dec_ref(v_mkTac_1715_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1746_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1746_);
lean_dec_ref(v___x_1746_);
return _res;
}
}
}
else
{
uint8_t v_tag_1750_; 
lean_dec(v_snd_1739_);
lean_dec(v___y_1730_);
lean_dec_ref(v_kp_1718_);
lean_dec_ref(v_goal_1716_);
lean_dec_ref(v_mkTac_1715_);
v_tag_1750_ = 1;
struct lean_results_1 _res = {v___y_1742_, v_tag_1750_};
return _res;
}
}
else
{
lean_dec(v_snd_1739_);
lean_dec(v___y_1730_);
lean_dec_ref(v_kp_1718_);
lean_dec_ref(v_goal_1716_);
return l_Lean_Meta_Grind_Action_closeWith(v_mkTac_1715_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
}
}
}
else
{
uint8_t v_tag_1753_; 
lean_dec(v___y_1730_);
lean_dec_ref(v_kp_1718_);
lean_dec_ref(v_kna_1717_);
lean_dec_ref(v_goal_1716_);
lean_dec_ref(v_mkTac_1715_);
v_tag_1753_ = 1;
struct lean_results_1 _res = {v___y_1733_, v_tag_1753_};
return _res;
}
}
else
{
uint8_t v_tag_1754_; 
lean_dec_ref(v___f_1729_);
lean_dec_ref(v_kp_1718_);
lean_dec_ref(v_kna_1717_);
lean_dec_ref(v_goal_1716_);
lean_dec_ref(v_mkTac_1715_);
v_tag_1754_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1754_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_terminalAction___boxed(lean_object* v_check_1755_, lean_object* v_mkTac_1756_, lean_object* v_goal_1757_, lean_object* v_kna_1758_, lean_object* v_kp_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v_res_1770_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_terminalAction(v_check_1755_, v_mkTac_1756_, v_goal_1757_, v_kna_1758_, v_kp_1759_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v_res_1770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1770_, 0, _res.v0);
}
lean_dec(v_a_1768_);
lean_dec_ref(v_a_1767_);
lean_dec(v_a_1766_);
lean_dec_ref(v_a_1765_);
lean_dec(v_a_1764_);
lean_dec_ref(v_a_1763_);
lean_dec(v_a_1762_);
lean_dec_ref(v_a_1761_);
lean_dec(v_a_1760_);
return v_res_1770_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0(lean_object* v_msgData_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_){
_start:
{
lean_object* v___x_1777_; lean_object* v_env_1778_; uint8_t v___x_1779_; lean_object* v_env_1780_; lean_object* v___x_1781_; lean_object* v_toCold_1782_; lean_object* v_mctx_1783_; lean_object* v_lctx_1784_; lean_object* v_options_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; uint8_t v_tag_1788_; 
v___x_1777_ = lean_st_ref_get(v___y_1775_);
v_env_1778_ = lean_ctor_get(v___x_1777_, 0);
lean_inc_ref(v_env_1778_);
lean_dec(v___x_1777_);
v___x_1779_ = 0;
v_env_1780_ = l_Lean_Environment_setRecordingDeps(v_env_1778_, v___x_1779_);
v___x_1781_ = lean_st_ref_get(v___y_1773_);
v_toCold_1782_ = lean_ctor_get(v___y_1774_, 0);
v_mctx_1783_ = lean_ctor_get(v___x_1781_, 0);
lean_inc_ref(v_mctx_1783_);
lean_dec(v___x_1781_);
v_lctx_1784_ = lean_ctor_get(v___y_1772_, 2);
v_options_1785_ = lean_ctor_get(v_toCold_1782_, 2);
lean_inc_ref(v_options_1785_);
lean_inc_ref(v_lctx_1784_);
v___x_1786_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1786_, 0, v_env_1780_);
lean_ctor_set(v___x_1786_, 1, v_mctx_1783_);
lean_ctor_set(v___x_1786_, 2, v_lctx_1784_);
lean_ctor_set(v___x_1786_, 3, v_options_1785_);
v___x_1787_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1787_, 0, v___x_1786_);
lean_ctor_set(v___x_1787_, 1, v_msgData_1771_);
v_tag_1788_ = 0;
struct lean_results_1 _res = {v___x_1787_, v_tag_1788_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0___boxed(lean_object* v_msgData_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
lean_object* v_res_1795_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0(v_msgData_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_);
v_res_1795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1795_, 0, _res.v0);
}
lean_dec(v___y_1793_);
lean_dec_ref(v___y_1792_);
lean_dec(v___y_1791_);
lean_dec_ref(v___y_1790_);
return v_res_1795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg(lean_object* v_msg_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v_ref_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; lean_object* v___x_1805_; uint8_t v_tag_1806_; 
v_ref_1802_ = lean_ctor_get(v___y_1799_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0(v_msg_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
lean_inc(v_ref_1802_);
v___x_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1805_, 0, v_ref_1802_);
lean_ctor_set(v___x_1805_, 1, v___y_1803_);
v_tag_1806_ = 1;
struct lean_results_1 _res = {v___x_1805_, v_tag_1806_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg___boxed(lean_object* v_msg_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_){
_start:
{
lean_object* v_res_1813_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg(v_msg_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_);
v_res_1813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1813_, 0, _res.v0);
}
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
return v_res_1813_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3_spec__4(lean_object* v_opts_1814_, lean_object* v_opt_1815_){
_start:
{
lean_object* v_name_1816_; lean_object* v_defValue_1817_; lean_object* v_map_1818_; lean_object* v___x_1819_; 
v_name_1816_ = lean_ctor_get(v_opt_1815_, 0);
v_defValue_1817_ = lean_ctor_get(v_opt_1815_, 1);
v_map_1818_ = lean_ctor_get(v_opts_1814_, 0);
v___x_1819_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1818_, v_name_1816_);
if (!lean_is_scalar(v___x_1819_))
{
lean_object* v_val_1821_; 
v_val_1821_ = lean_ctor_get(v___x_1819_, 0);
lean_inc(v_val_1821_);
lean_dec_ref_known(v___x_1819_, 1);
if (lean_obj_tag(v_val_1821_) == 1)
{
uint8_t v_v_1822_; 
v_v_1822_ = lean_ctor_get_uint8(v_val_1821_, 0);
lean_dec_ref_known(v_val_1821_, 0);
return v_v_1822_;
}
else
{
uint8_t v___x_1823_; 
lean_dec(v_val_1821_);
v___x_1823_ = lean_unbox(v_defValue_1817_);
return v___x_1823_;
}
}
else
{
uint8_t v___x_1820_; 
v___x_1820_ = lean_unbox(v_defValue_1817_);
return v___x_1820_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_opts_1824_, lean_object* v_opt_1825_){
_start:
{
uint8_t v_res_1826_; lean_object* v_r_1827_; 
v_res_1826_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3_spec__4(v_opts_1824_, v_opt_1825_);
lean_dec_ref(v_opt_1825_);
lean_dec_ref(v_opts_1824_);
v_r_1827_ = lean_box(v_res_1826_);
return v_r_1827_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0(uint8_t v_suppressElabErrors_1835_, lean_object* v_x_1836_){
_start:
{
if (lean_obj_tag(v_x_1836_) == 1)
{
lean_object* v_pre_1837_; 
v_pre_1837_ = lean_ctor_get(v_x_1836_, 0);
switch(lean_obj_tag(v_pre_1837_))
{
case 1:
{
lean_object* v_pre_1838_; 
v_pre_1838_ = lean_ctor_get(v_pre_1837_, 0);
switch(lean_obj_tag(v_pre_1838_))
{
case 0:
{
lean_object* v_str_1839_; lean_object* v_str_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; 
v_str_1839_ = lean_ctor_get(v_x_1836_, 1);
v_str_1840_ = lean_ctor_get(v_pre_1837_, 1);
v___x_1841_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__0));
v___x_1842_ = lean_string_dec_eq(v_str_1840_, v___x_1841_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1843_ = ((lean_object*)(l_Lean_Meta_Grind_Action_run___lam__0___closed__2));
v___x_1844_ = lean_string_dec_eq(v_str_1840_, v___x_1843_);
if (v___x_1844_ == 0)
{
return v___x_1844_;
}
else
{
lean_object* v___x_1845_; uint8_t v___x_1846_; 
v___x_1845_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__1));
v___x_1846_ = lean_string_dec_eq(v_str_1839_, v___x_1845_);
if (v___x_1846_ == 0)
{
return v___x_1846_;
}
else
{
return v_suppressElabErrors_1835_;
}
}
}
else
{
lean_object* v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__2));
v___x_1848_ = lean_string_dec_eq(v_str_1839_, v___x_1847_);
if (v___x_1848_ == 0)
{
return v___x_1848_;
}
else
{
return v_suppressElabErrors_1835_;
}
}
}
case 1:
{
lean_object* v_pre_1849_; 
v_pre_1849_ = lean_ctor_get(v_pre_1838_, 0);
if (lean_obj_tag(v_pre_1849_) == 0)
{
lean_object* v_str_1850_; lean_object* v_str_1851_; lean_object* v_str_1852_; lean_object* v___x_1853_; uint8_t v___x_1854_; 
v_str_1850_ = lean_ctor_get(v_x_1836_, 1);
v_str_1851_ = lean_ctor_get(v_pre_1837_, 1);
v_str_1852_ = lean_ctor_get(v_pre_1838_, 1);
v___x_1853_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__3));
v___x_1854_ = lean_string_dec_eq(v_str_1852_, v___x_1853_);
if (v___x_1854_ == 0)
{
return v___x_1854_;
}
else
{
lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__4));
v___x_1856_ = lean_string_dec_eq(v_str_1851_, v___x_1855_);
if (v___x_1856_ == 0)
{
return v___x_1856_;
}
else
{
lean_object* v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__5));
v___x_1858_ = lean_string_dec_eq(v_str_1850_, v___x_1857_);
if (v___x_1858_ == 0)
{
return v___x_1858_;
}
else
{
return v_suppressElabErrors_1835_;
}
}
}
}
else
{
uint8_t v___x_1859_; 
v___x_1859_ = 0;
return v___x_1859_;
}
}
default: 
{
uint8_t v___x_1860_; 
v___x_1860_ = 0;
return v___x_1860_;
}
}
}
case 0:
{
lean_object* v_str_1861_; lean_object* v___x_1862_; uint8_t v___x_1863_; 
v_str_1861_ = lean_ctor_get(v_x_1836_, 1);
v___x_1862_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___closed__6));
v___x_1863_ = lean_string_dec_eq(v_str_1861_, v___x_1862_);
if (v___x_1863_ == 0)
{
return v___x_1863_;
}
else
{
return v_suppressElabErrors_1835_;
}
}
default: 
{
uint8_t v___x_1864_; 
v___x_1864_ = 0;
return v___x_1864_;
}
}
}
else
{
uint8_t v___x_1865_; 
v___x_1865_ = 0;
return v___x_1865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_1866_, lean_object* v_x_1867_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1868_; uint8_t v_res_1869_; lean_object* v_r_1870_; 
v_suppressElabErrors_boxed_1868_ = lean_unbox(v_suppressElabErrors_1866_);
v_res_1869_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0(v_suppressElabErrors_boxed_1868_, v_x_1867_);
lean_dec(v_x_1867_);
v_r_1870_ = lean_box(v_res_1869_);
return v_r_1870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg(lean_object* v_ref_1872_, lean_object* v_msgData_1873_, uint8_t v_severity_1874_, uint8_t v_isSilent_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
uint8_t v___y_1882_; uint8_t v___y_1883_; lean_object* v___y_1884_; lean_object* v___y_1885_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v_toCold_1889_; lean_object* v___y_1890_; lean_object* v___y_1919_; lean_object* v___y_1920_; uint8_t v___y_1921_; uint8_t v___y_1922_; uint8_t v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; uint8_t v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; lean_object* v___y_1944_; uint8_t v___y_1945_; lean_object* v___y_1946_; uint8_t v___y_1950_; uint8_t v___y_1951_; uint8_t v___x_1961_; uint8_t v___y_1963_; uint8_t v___x_1969_; 
v___x_1961_ = 2;
v___x_1969_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1874_, v___x_1961_);
if (v___x_1969_ == 0)
{
v___y_1963_ = v___x_1969_;
goto v___jp_1962_;
}
else
{
uint8_t v___x_1970_; 
lean_inc_ref(v_msgData_1873_);
v___x_1970_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1873_);
if (v___x_1970_ == 0)
{
v___y_1963_ = v___x_1970_;
goto v___jp_1962_;
}
else
{
lean_object* v___x_1971_; uint8_t v_tag_1972_; 
lean_dec_ref(v_msgData_1873_);
v___x_1971_ = lean_box(0);
v_tag_1972_ = 0;
struct lean_results_1 _res = {v___x_1971_, v_tag_1972_};
return _res;
}
}
v___jp_1881_:
{
lean_object* v_currNamespace_1891_; lean_object* v_openDecls_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v_env_1897_; lean_object* v_nextMacroScope_1898_; lean_object* v_ngen_1899_; lean_object* v_auxDeclNGen_1900_; lean_object* v_traceState_1901_; lean_object* v_cache_1902_; lean_object* v_recordedDeps_1903_; lean_object* v_messages_1904_; lean_object* v_infoState_1905_; lean_object* v_snapshotTasks_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1917_; 
v_currNamespace_1891_ = lean_ctor_get(v_toCold_1889_, 4);
v_openDecls_1892_ = lean_ctor_get(v_toCold_1889_, 5);
lean_inc(v_openDecls_1892_);
lean_inc(v_currNamespace_1891_);
v___x_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1893_, 0, v_currNamespace_1891_);
lean_ctor_set(v___x_1893_, 1, v_openDecls_1892_);
v___x_1894_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1893_);
lean_ctor_set(v___x_1894_, 1, v___y_1888_);
lean_inc_ref(v___y_1886_);
lean_inc_ref(v___y_1887_);
v___x_1895_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1895_, 0, v___y_1887_);
lean_ctor_set(v___x_1895_, 1, v___y_1885_);
lean_ctor_set(v___x_1895_, 2, v___y_1884_);
lean_ctor_set(v___x_1895_, 3, v___y_1886_);
lean_ctor_set(v___x_1895_, 4, v___x_1894_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*5, v___y_1882_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*5 + 1, v___y_1883_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*5 + 2, v_isSilent_1875_);
v___x_1896_ = lean_st_ref_take(v___y_1890_);
v_env_1897_ = lean_ctor_get(v___x_1896_, 0);
v_nextMacroScope_1898_ = lean_ctor_get(v___x_1896_, 1);
v_ngen_1899_ = lean_ctor_get(v___x_1896_, 2);
v_auxDeclNGen_1900_ = lean_ctor_get(v___x_1896_, 3);
v_traceState_1901_ = lean_ctor_get(v___x_1896_, 4);
v_cache_1902_ = lean_ctor_get(v___x_1896_, 5);
v_recordedDeps_1903_ = lean_ctor_get(v___x_1896_, 6);
v_messages_1904_ = lean_ctor_get(v___x_1896_, 7);
v_infoState_1905_ = lean_ctor_get(v___x_1896_, 8);
v_snapshotTasks_1906_ = lean_ctor_get(v___x_1896_, 9);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1896_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1908_ = v___x_1896_;
v_isShared_1909_ = v_isSharedCheck_1917_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_snapshotTasks_1906_);
lean_inc(v_infoState_1905_);
lean_inc(v_messages_1904_);
lean_inc(v_recordedDeps_1903_);
lean_inc(v_cache_1902_);
lean_inc(v_traceState_1901_);
lean_inc(v_auxDeclNGen_1900_);
lean_inc(v_ngen_1899_);
lean_inc(v_nextMacroScope_1898_);
lean_inc(v_env_1897_);
lean_dec(v___x_1896_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1917_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1913_; 
v___x_1910_ = lean_box(0);
v___x_1911_ = l_Lean_MessageLog_add(v___x_1895_, v_messages_1904_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 7, v___x_1911_);
v___x_1913_ = v___x_1908_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v_env_1897_);
lean_ctor_set(v_reuseFailAlloc_1916_, 1, v_nextMacroScope_1898_);
lean_ctor_set(v_reuseFailAlloc_1916_, 2, v_ngen_1899_);
lean_ctor_set(v_reuseFailAlloc_1916_, 3, v_auxDeclNGen_1900_);
lean_ctor_set(v_reuseFailAlloc_1916_, 4, v_traceState_1901_);
lean_ctor_set(v_reuseFailAlloc_1916_, 5, v_cache_1902_);
lean_ctor_set(v_reuseFailAlloc_1916_, 6, v_recordedDeps_1903_);
lean_ctor_set(v_reuseFailAlloc_1916_, 7, v___x_1911_);
lean_ctor_set(v_reuseFailAlloc_1916_, 8, v_infoState_1905_);
lean_ctor_set(v_reuseFailAlloc_1916_, 9, v_snapshotTasks_1906_);
v___x_1913_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
lean_object* v___x_1914_; uint8_t v_tag_1915_; 
v___x_1914_ = lean_st_ref_put(v___y_1890_, v___x_1913_);
v_tag_1915_ = 0;
struct lean_results_1 _res = {v___x_1910_, v_tag_1915_};
return _res;
}
}
}
v___jp_1918_:
{
lean_object* v_fileName_1927_; lean_object* v_fileMap_1928_; lean_object* v___x_1929_; lean_object* v___y_1930_; uint8_t v___y_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v_fileName_1927_ = lean_ctor_get(v___y_1924_, 0);
v_fileMap_1928_ = lean_ctor_get(v___y_1924_, 1);
v___x_1929_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1873_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0_spec__0(v___x_1929_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1928_, 2);
v___x_1932_ = l_Lean_FileMap_toPosition(v_fileMap_1928_, v___y_1925_);
lean_dec(v___y_1925_);
v___x_1933_ = l_Lean_FileMap_toPosition(v_fileMap_1928_, v___y_1926_);
lean_dec(v___y_1926_);
v___x_1934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1933_);
v___x_1935_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___closed__0));
if (v___y_1923_ == 0)
{
lean_dec_ref(v___y_1920_);
v___y_1882_ = v___y_1921_;
v___y_1883_ = v___y_1922_;
v___y_1884_ = v___x_1934_;
v___y_1885_ = v___x_1932_;
v___y_1886_ = v___x_1935_;
v___y_1887_ = v_fileName_1927_;
v___y_1888_ = v___y_1930_;
v_toCold_1889_ = v___y_1919_;
v___y_1890_ = v___y_1879_;
goto v___jp_1881_;
}
else
{
uint8_t v___x_1936_; 
lean_inc(v___y_1930_);
v___x_1936_ = l_Lean_MessageData_hasTag(v___y_1920_, v___y_1930_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1937_; uint8_t v_tag_1938_; 
lean_dec_ref_known(v___x_1934_, 1);
lean_dec_ref(v___x_1932_);
lean_dec(v___y_1930_);
v___x_1937_ = lean_box(0);
v_tag_1938_ = 0;
struct lean_results_1 _res = {v___x_1937_, v_tag_1938_};
return _res;
}
else
{
v___y_1882_ = v___y_1921_;
v___y_1883_ = v___y_1922_;
v___y_1884_ = v___x_1934_;
v___y_1885_ = v___x_1932_;
v___y_1886_ = v___x_1935_;
v___y_1887_ = v_fileName_1927_;
v___y_1888_ = v___y_1930_;
v_toCold_1889_ = v___y_1919_;
v___y_1890_ = v___y_1879_;
goto v___jp_1881_;
}
}
}
v___jp_1939_:
{
lean_object* v___x_1947_; 
v___x_1947_ = l_Lean_Syntax_getTailPos_x3f(v___y_1944_, v___y_1943_);
lean_dec(v___y_1944_);
if (!lean_is_scalar(v___x_1947_))
{
lean_object* v_val_1948_; 
v_val_1948_ = lean_ctor_get(v___x_1947_, 0);
lean_inc(v_val_1948_);
lean_dec_ref_known(v___x_1947_, 1);
v___y_1919_ = v___y_1941_;
v___y_1920_ = v___y_1942_;
v___y_1921_ = v___y_1943_;
v___y_1922_ = v___y_1945_;
v___y_1923_ = v___y_1940_;
v___y_1924_ = v___y_1941_;
v___y_1925_ = v___y_1946_;
v___y_1926_ = v_val_1948_;
goto v___jp_1918_;
}
else
{
lean_inc(v___y_1946_);
v___y_1919_ = v___y_1941_;
v___y_1920_ = v___y_1942_;
v___y_1921_ = v___y_1943_;
v___y_1922_ = v___y_1945_;
v___y_1923_ = v___y_1940_;
v___y_1924_ = v___y_1941_;
v___y_1925_ = v___y_1946_;
v___y_1926_ = v___y_1946_;
goto v___jp_1918_;
}
}
v___jp_1949_:
{
lean_object* v_toCold_1952_; lean_object* v_ref_1953_; uint8_t v_suppressElabErrors_1954_; lean_object* v___x_1955_; lean_object* v___f_1956_; lean_object* v_ref_1957_; lean_object* v___x_1958_; 
v_toCold_1952_ = lean_ctor_get(v___y_1878_, 0);
v_ref_1953_ = lean_ctor_get(v___y_1878_, 2);
v_suppressElabErrors_1954_ = lean_ctor_get_uint8(v___y_1878_, sizeof(void*)*3 + 2);
v___x_1955_ = lean_box(v_suppressElabErrors_1954_);
v___f_1956_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1956_, 0, v___x_1955_);
v_ref_1957_ = l_Lean_replaceRef(v_ref_1872_, v_ref_1953_);
v___x_1958_ = l_Lean_Syntax_getPos_x3f(v_ref_1957_, v___y_1950_);
if (!lean_is_scalar(v___x_1958_))
{
lean_object* v_val_1960_; 
v_val_1960_ = lean_ctor_get(v___x_1958_, 0);
lean_inc(v_val_1960_);
lean_dec_ref_known(v___x_1958_, 1);
v___y_1940_ = v_suppressElabErrors_1954_;
v___y_1941_ = v_toCold_1952_;
v___y_1942_ = v___f_1956_;
v___y_1943_ = v___y_1950_;
v___y_1944_ = v_ref_1957_;
v___y_1945_ = v___y_1951_;
v___y_1946_ = v_val_1960_;
goto v___jp_1939_;
}
else
{
lean_object* v___x_1959_; 
v___x_1959_ = lean_unsigned_to_nat(0u);
v___y_1940_ = v_suppressElabErrors_1954_;
v___y_1941_ = v_toCold_1952_;
v___y_1942_ = v___f_1956_;
v___y_1943_ = v___y_1950_;
v___y_1944_ = v_ref_1957_;
v___y_1945_ = v___y_1951_;
v___y_1946_ = v___x_1959_;
goto v___jp_1939_;
}
}
v___jp_1962_:
{
uint8_t v___x_1964_; uint8_t v___x_1965_; 
v___x_1964_ = 1;
v___x_1965_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1874_, v___x_1964_);
if (v___x_1965_ == 0)
{
v___y_1950_ = v___y_1963_;
v___y_1951_ = v_severity_1874_;
goto v___jp_1949_;
}
else
{
lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1966_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1878_);
v___x_1967_ = l_Lean_warningAsError;
v___x_1968_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3_spec__4(v___x_1966_, v___x_1967_);
lean_dec_ref(v___x_1966_);
if (v___x_1968_ == 0)
{
v___y_1950_ = v___y_1963_;
v___y_1951_ = v_severity_1874_;
goto v___jp_1949_;
}
else
{
v___y_1950_ = v___y_1963_;
v___y_1951_ = v___x_1961_;
goto v___jp_1949_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_ref_1973_, lean_object* v_msgData_1974_, lean_object* v_severity_1975_, lean_object* v_isSilent_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
uint8_t v_severity_boxed_1982_; uint8_t v_isSilent_boxed_1983_; lean_object* v_res_1984_; 
v_severity_boxed_1982_ = lean_unbox(v_severity_1975_);
v_isSilent_boxed_1983_ = lean_unbox(v_isSilent_1976_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg(v_ref_1973_, v_msgData_1974_, v_severity_boxed_1982_, v_isSilent_boxed_1983_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_);
v_res_1984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1984_, 0, _res.v0);
}
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec_ref(v___y_1977_);
lean_dec(v_ref_1973_);
return v_res_1984_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2(lean_object* v_msgData_1985_, uint8_t v_severity_1986_, uint8_t v_isSilent_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v_ref_1998_; 
v_ref_1998_ = lean_ctor_get(v___y_1995_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg(v_ref_1998_, v_msgData_1985_, v_severity_1986_, v_isSilent_1987_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2___boxed(lean_object* v_msgData_2001_, lean_object* v_severity_2002_, lean_object* v_isSilent_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_){
_start:
{
uint8_t v_severity_boxed_2014_; uint8_t v_isSilent_boxed_2015_; lean_object* v_res_2016_; 
v_severity_boxed_2014_ = lean_unbox(v_severity_2002_);
v_isSilent_boxed_2015_ = lean_unbox(v_isSilent_2003_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2(v_msgData_2001_, v_severity_boxed_2014_, v_isSilent_boxed_2015_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_);
v_res_2016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2016_, 0, _res.v0);
}
lean_dec(v___y_2012_);
lean_dec_ref(v___y_2011_);
lean_dec(v___y_2010_);
lean_dec_ref(v___y_2009_);
lean_dec(v___y_2008_);
lean_dec_ref(v___y_2007_);
lean_dec(v___y_2006_);
lean_dec_ref(v___y_2005_);
lean_dec(v___y_2004_);
return v_res_2016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1(lean_object* v_msgData_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_){
_start:
{
uint8_t v___x_2028_; uint8_t v___x_2029_; 
v___x_2028_ = 1;
v___x_2029_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2(v_msgData_2017_, v___x_2028_, v___x_2029_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1___boxed(lean_object* v_msgData_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
lean_object* v_res_2043_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1(v_msgData_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v_res_2043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2043_, 0, _res.v0);
}
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
return v_res_2043_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__1(void){
_start:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2045_ = ((lean_object*)(l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__0));
v___x_2046_ = l_Lean_stringToMessageData(v___x_2045_);
return v___x_2046_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__3(void){
_start:
{
lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2048_ = ((lean_object*)(l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__2));
v___x_2049_ = l_Lean_stringToMessageData(v___x_2048_);
return v___x_2049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkTactic___redArg(uint8_t v_warnOnly_2050_, lean_object* v_goal_2051_, lean_object* v_kp_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v___y_2063_; uint8_t v___y_2064_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v_a_2054_, v_a_2055_, v_a_2059_, v_a_2061_);
v___y_2063_ = _res.v0;
v___y_2064_ = _res.v1;
}
if (v___y_2064_ == 0)
{
lean_object* v___x_2065_; 
lean_inc(v_a_2061_);
lean_inc_ref(v_a_2060_);
lean_inc(v_a_2059_);
lean_inc_ref(v_a_2058_);
lean_inc(v_a_2057_);
lean_inc_ref(v_a_2056_);
lean_inc(v_a_2055_);
lean_inc_ref(v_a_2054_);
lean_inc(v_a_2053_);
lean_inc_ref(v_goal_2051_);
v___x_2065_ = lean_apply_11(v_kp_2052_, v_goal_2051_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, lean_box(0));
if (lean_ptr_tag(v___x_2065_) == 0)
{
lean_object* v_a_2066_; 
v_a_2066_ = lean_ctor_get(v___x_2065_, 0);
lean_inc(v_a_2066_);
if (lean_obj_tag(v_a_2066_) == 0)
{
lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2103_; 
v_isSharedCheck_2103_ = !lean_is_exclusive(v___x_2065_);
if (v_isSharedCheck_2103_ == 0)
{
lean_object* v_unused_2104_; 
v_unused_2104_ = lean_ctor_get(v___x_2065_, 0);
lean_dec(v_unused_2104_);
v___x_2068_ = v___x_2065_;
v_isShared_2069_ = v_isSharedCheck_2103_;
goto v_resetjp_2067_;
}
else
{
lean_dec(v___x_2065_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2103_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v_seq_2070_; lean_object* v___y_2071_; uint8_t v___y_2072_; 
v_seq_2070_ = lean_ctor_get(v_a_2066_, 0);
lean_inc(v_seq_2070_);
lean_inc_ref(v_goal_2051_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt(v___y_2063_, v_goal_2051_, v_seq_2070_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_);
v___y_2071_ = _res.v0;
v___y_2072_ = _res.v1;
}
if (v___y_2072_ == 0)
{
uint8_t v___x_2073_; 
v___x_2073_ = lean_unbox(v___y_2071_);
lean_dec(v___y_2071_);
if (v___x_2073_ == 0)
{
lean_object* v___y_2074_; uint8_t v___y_2075_; lean_object* v_mvarId_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2099_; 
lean_inc(v_seq_2070_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkGrindNext___redArg(v_seq_2070_, v_a_2060_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
v_mvarId_2076_ = lean_ctor_get(v_goal_2051_, 1);
v_isSharedCheck_2099_ = !lean_is_exclusive(v_goal_2051_);
if (v_isSharedCheck_2099_ == 0)
{
lean_object* v_unused_2100_; 
v_unused_2100_ = lean_ctor_get(v_goal_2051_, 0);
lean_dec(v_unused_2100_);
v___x_2078_ = v_goal_2051_;
v_isShared_2079_ = v_isSharedCheck_2099_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_mvarId_2076_);
lean_dec(v_goal_2051_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2099_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2084_; 
v___x_2080_ = lean_obj_once(&l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__1, &l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__1);
v___x_2081_ = l_Lean_MessageData_ofSyntax(v___y_2074_);
v___x_2082_ = l_Lean_indentD(v___x_2081_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set_tag(v___x_2078_, 8);
lean_ctor_set(v___x_2078_, 1, v___x_2082_);
lean_ctor_set(v___x_2078_, 0, v___x_2080_);
v___x_2084_ = v___x_2078_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v___x_2080_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v___x_2082_);
v___x_2084_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2088_; 
v___x_2085_ = lean_obj_once(&l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__3, &l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Action_checkTactic___redArg___closed__3);
v___x_2086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2084_);
lean_ctor_set(v___x_2086_, 1, v___x_2085_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set_tag(v___x_2068_, 2);
lean_ctor_set(v___x_2068_, 0, v_mvarId_2076_);
v___x_2088_ = v___x_2068_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_mvarId_2076_);
v___x_2088_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2086_);
lean_ctor_set(v___x_2089_, 1, v___x_2088_);
if (v_warnOnly_2050_ == 0)
{
lean_object* v___y_2090_; uint8_t v___y_2091_; uint8_t v_tag_2092_; 
lean_dec_ref_known(v_a_2066_, 1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg(v___x_2089_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
v_tag_2092_ = 1;
struct lean_results_1 _res = {v___y_2090_, v_tag_2092_};
return _res;
}
else
{
lean_object* v___y_2093_; uint8_t v___y_2094_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1(v___x_2089_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
uint8_t v_tag_2095_; 
lean_dec(v___y_2093_);
v_tag_2095_ = 0;
struct lean_results_1 _res = {v_a_2066_, v_tag_2095_};
return _res;
}
else
{
uint8_t v_tag_2096_; 
lean_dec_ref_known(v_a_2066_, 1);
v_tag_2096_ = 1;
struct lean_results_1 _res = {v___y_2093_, v_tag_2096_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2101_; 
lean_del_object(v___x_2068_);
lean_dec_ref(v_goal_2051_);
v_tag_2101_ = 0;
struct lean_results_1 _res = {v_a_2066_, v_tag_2101_};
return _res;
}
}
else
{
uint8_t v_tag_2102_; 
lean_dec_ref_known(v_a_2066_, 1);
lean_del_object(v___x_2068_);
lean_dec_ref(v_goal_2051_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2071_, v_tag_2102_};
return _res;
}
}
}
else
{
lean_dec(v_a_2066_);
lean_dec(v___y_2063_);
lean_dec_ref(v_goal_2051_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2065_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2065_);
lean_dec_ref(v___x_2065_);
return _res;
}
}
else
{
lean_dec(v___y_2063_);
lean_dec_ref(v_goal_2051_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2065_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2065_);
lean_dec_ref(v___x_2065_);
return _res;
}
}
else
{
uint8_t v_tag_2105_; 
lean_dec_ref(v_kp_2052_);
lean_dec_ref(v_goal_2051_);
v_tag_2105_ = 1;
struct lean_results_1 _res = {v___y_2063_, v_tag_2105_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkTactic___redArg___boxed(lean_object* v_warnOnly_2106_, lean_object* v_goal_2107_, lean_object* v_kp_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_){
_start:
{
uint8_t v_warnOnly_boxed_2119_; lean_object* v_res_2120_; 
v_warnOnly_boxed_2119_ = lean_unbox(v_warnOnly_2106_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkTactic___redArg(v_warnOnly_boxed_2119_, v_goal_2107_, v_kp_2108_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_);
v_res_2120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2120_, 0, _res.v0);
}
lean_dec(v_a_2117_);
lean_dec_ref(v_a_2116_);
lean_dec(v_a_2115_);
lean_dec_ref(v_a_2114_);
lean_dec(v_a_2113_);
lean_dec_ref(v_a_2112_);
lean_dec(v_a_2111_);
lean_dec_ref(v_a_2110_);
lean_dec(v_a_2109_);
return v_res_2120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_checkTactic(uint8_t v_warnOnly_2121_, lean_object* v_goal_2122_, lean_object* v_x_2123_, lean_object* v_kp_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_){
_start:
{
return l_Lean_Meta_Grind_Action_checkTactic___redArg(v_warnOnly_2121_, v_goal_2122_, v_kp_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_checkTactic___boxed(lean_object* v_warnOnly_2137_, lean_object* v_goal_2138_, lean_object* v_x_2139_, lean_object* v_kp_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_){
_start:
{
uint8_t v_warnOnly_boxed_2151_; lean_object* v_res_2152_; 
v_warnOnly_boxed_2151_ = lean_unbox(v_warnOnly_2137_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkTactic(v_warnOnly_boxed_2151_, v_goal_2138_, v_x_2139_, v_kp_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
v_res_2152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2152_, 0, _res.v0);
}
lean_dec(v_a_2149_);
lean_dec_ref(v_a_2148_);
lean_dec(v_a_2147_);
lean_dec_ref(v_a_2146_);
lean_dec(v_a_2145_);
lean_dec_ref(v_a_2144_);
lean_dec(v_a_2143_);
lean_dec_ref(v_a_2142_);
lean_dec(v_a_2141_);
lean_dec_ref(v_x_2139_);
return v_res_2152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0(lean_object* v_00_u03b1_2153_, lean_object* v_msg_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___redArg(v_msg_2154_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0___boxed(lean_object* v_00_u03b1_2167_, lean_object* v_msg_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v_res_2179_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Action_checkTactic_spec__0(v_00_u03b1_2167_, v_msg_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v_res_2179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2179_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
return v_res_2179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3(lean_object* v_ref_2180_, lean_object* v_msgData_2181_, uint8_t v_severity_2182_, uint8_t v_isSilent_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___redArg(v_ref_2180_, v_msgData_2181_, v_severity_2182_, v_isSilent_2183_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3___boxed(lean_object* v_ref_2196_, lean_object* v_msgData_2197_, lean_object* v_severity_2198_, lean_object* v_isSilent_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_){
_start:
{
uint8_t v_severity_boxed_2210_; uint8_t v_isSilent_boxed_2211_; lean_object* v_res_2212_; 
v_severity_boxed_2210_ = lean_unbox(v_severity_2198_);
v_isSilent_boxed_2211_ = lean_unbox(v_isSilent_2199_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Grind_Action_checkTactic_spec__1_spec__2_spec__3(v_ref_2196_, v_msgData_2197_, v_severity_boxed_2210_, v_isSilent_boxed_2211_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_);
v_res_2212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2212_, 0, _res.v0);
}
lean_dec(v___y_2208_);
lean_dec_ref(v___y_2207_);
lean_dec(v___y_2206_);
lean_dec_ref(v___y_2205_);
lean_dec(v___y_2204_);
lean_dec_ref(v___y_2203_);
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
lean_dec(v___y_2200_);
lean_dec(v_ref_2196_);
return v_res_2212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_solverAction___lam__0(lean_object* v_goal_2213_, lean_object* v_check_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2225_ = lean_st_mk_ref(v_goal_2213_);
lean_inc(v___x_2225_);
v___x_2226_ = lean_apply_11(v_check_2214_, v___x_2225_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, lean_box(0));
if (lean_ptr_tag(v___x_2226_) == 0)
{
lean_object* v_a_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; uint8_t v_tag_2230_; 
v_a_2227_ = lean_ctor_get(v___x_2226_, 0);
lean_inc(v_a_2227_);
lean_dec_ref_known(v___x_2226_, 1);
v___x_2228_ = lean_st_ref_get(v___x_2225_);
lean_dec(v___x_2225_);
v___x_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2229_, 0, v_a_2227_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
v_tag_2230_ = 0;
struct lean_results_1 _res = {v___x_2229_, v_tag_2230_};
return _res;
}
else
{
lean_object* v_a_2231_; uint8_t v_tag_2232_; 
lean_dec(v___x_2225_);
v_a_2231_ = lean_ctor_get(v___x_2226_, 0);
lean_inc(v_a_2231_);
lean_dec_ref_known(v___x_2226_, 1);
v_tag_2232_ = 1;
struct lean_results_1 _res = {v_a_2231_, v_tag_2232_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_solverAction___lam__0___boxed(lean_object* v_goal_2233_, lean_object* v_check_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v_res_2245_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_solverAction___lam__0(v_goal_2233_, v_check_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
v_res_2245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2245_, 0, _res.v0);
}
return v_res_2245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_solverAction___lam__1(lean_object* v_snd_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_){
_start:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2257_ = lean_st_mk_ref(v_snd_2246_);
v___x_2258_ = lean_grind_process_to_do(v___x_2257_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_);
if (lean_ptr_tag(v___x_2258_) == 0)
{
lean_object* v___x_2259_; lean_object* v___x_2260_; uint8_t v_tag_2261_; 
lean_dec_ref_known(v___x_2258_, 1);
v___x_2259_ = lean_st_ref_get(v___x_2257_);
v___x_2260_ = lean_st_ref_get(v___x_2257_);
lean_dec(v___x_2257_);
lean_dec(v___x_2260_);
v_tag_2261_ = 0;
struct lean_results_1 _res = {v___x_2259_, v_tag_2261_};
return _res;
}
else
{
lean_object* v_a_2262_; uint8_t v_tag_2263_; 
lean_dec(v___x_2257_);
v_a_2262_ = lean_ctor_get(v___x_2258_, 0);
lean_inc(v_a_2262_);
lean_dec_ref_known(v___x_2258_, 1);
v_tag_2263_ = 1;
struct lean_results_1 _res = {v_a_2262_, v_tag_2263_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_solverAction___lam__1___boxed(lean_object* v_snd_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_){
_start:
{
lean_object* v_res_2275_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_solverAction___lam__1(v_snd_2264_, v___y_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_);
v_res_2275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2275_, 0, _res.v0);
}
lean_dec(v___y_2273_);
lean_dec_ref(v___y_2272_);
lean_dec(v___y_2271_);
lean_dec_ref(v___y_2270_);
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
lean_dec(v___y_2265_);
return v_res_2275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_solverAction(lean_object* v_check_2276_, lean_object* v_mkTac_2277_, lean_object* v_goal_2278_, lean_object* v_kna_2279_, lean_object* v_kp_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_){
_start:
{
lean_object* v___f_2291_; lean_object* v___y_2292_; uint8_t v___y_2293_; 
lean_inc_ref(v_goal_2278_);
v___f_2291_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_solverAction___lam__0___boxed), 12, 2);
lean_closure_set(v___f_2291_, 0, v_goal_2278_);
lean_closure_set(v___f_2291_, 1, v_check_2276_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v_a_2282_, v_a_2283_, v_a_2287_, v_a_2289_);
v___y_2292_ = _res.v0;
v___y_2293_ = _res.v1;
}
if (v___y_2293_ == 0)
{
lean_object* v_mvarId_2294_; lean_object* v___y_2295_; uint8_t v___y_2296_; 
v_mvarId_2294_ = lean_ctor_get(v_goal_2278_, 1);
lean_inc(v_mvarId_2294_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(v_mvarId_2294_, v___f_2291_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
if (v___y_2296_ == 0)
{
lean_object* v_fst_2297_; lean_object* v_snd_2298_; lean_object* v___f_2299_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; uint8_t v___x_2327_; 
v_fst_2297_ = lean_ctor_get(v___y_2295_, 0);
lean_inc(v_fst_2297_);
v_snd_2298_ = lean_ctor_get(v___y_2295_, 1);
lean_inc_n(v_snd_2298_, 2);
lean_dec(v___y_2295_);
v___f_2299_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_solverAction___lam__1___boxed), 11, 1);
lean_closure_set(v___f_2299_, 0, v_snd_2298_);
v___x_2327_ = lean_unbox(v_fst_2297_);
lean_dec(v_fst_2297_);
switch(v___x_2327_)
{
case 0:
{
lean_object* v___x_2328_; 
lean_dec_ref(v___f_2299_);
lean_dec(v___y_2292_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
lean_inc(v_a_2289_);
lean_inc_ref(v_a_2288_);
lean_inc(v_a_2287_);
lean_inc_ref(v_a_2286_);
lean_inc(v_a_2285_);
lean_inc_ref(v_a_2284_);
lean_inc(v_a_2283_);
lean_inc_ref(v_a_2282_);
lean_inc(v_a_2281_);
v___x_2328_ = lean_apply_11(v_kna_2279_, v_snd_2298_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2328_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2328_);
lean_dec_ref(v___x_2328_);
return _res;
}
case 3:
{
lean_dec_ref(v___f_2299_);
lean_dec(v_snd_2298_);
lean_dec(v___y_2292_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_kna_2279_);
lean_dec_ref(v_goal_2278_);
return l_Lean_Meta_Grind_Action_closeWith(v_mkTac_2277_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_);
}
default: 
{
lean_dec_ref(v_kna_2279_);
v___y_2301_ = v_a_2281_;
v___y_2302_ = v_a_2282_;
v___y_2303_ = v_a_2283_;
v___y_2304_ = v_a_2284_;
v___y_2305_ = v_a_2285_;
v___y_2306_ = v_a_2286_;
v___y_2307_ = v_a_2287_;
v___y_2308_ = v_a_2288_;
v___y_2309_ = v_a_2289_;
goto v___jp_2300_;
}
}
v___jp_2300_:
{
lean_object* v_mvarId_2310_; lean_object* v___y_2311_; uint8_t v___y_2312_; 
v_mvarId_2310_ = lean_ctor_get(v_snd_2298_, 1);
lean_inc(v_mvarId_2310_);
lean_dec(v_snd_2298_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(v_mvarId_2310_, v___f_2299_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v___y_2311_ = _res.v0;
v___y_2312_ = _res.v1;
}
if (v___y_2312_ == 0)
{
lean_object* v_toGoalState_2313_; uint8_t v_inconsistent_2314_; 
v_toGoalState_2313_ = lean_ctor_get(v___y_2311_, 0);
v_inconsistent_2314_ = lean_ctor_get_uint8(v_toGoalState_2313_, sizeof(void*)*22 + 8);
if (v_inconsistent_2314_ == 0)
{
lean_object* v___y_2315_; uint8_t v___y_2316_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_2302_);
v___y_2315_ = _res.v0;
v___y_2316_ = _res.v1;
}
if (v___y_2316_ == 0)
{
uint8_t v_trace_2317_; 
v_trace_2317_ = lean_ctor_get_uint8(v___y_2315_, sizeof(void*)*19);
lean_dec(v___y_2315_);
if (v_trace_2317_ == 0)
{
lean_object* v___x_2318_; 
lean_dec(v___y_2292_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
lean_inc(v___y_2309_);
lean_inc_ref(v___y_2308_);
lean_inc(v___y_2307_);
lean_inc_ref(v___y_2306_);
lean_inc(v___y_2305_);
lean_inc_ref(v___y_2304_);
lean_inc(v___y_2303_);
lean_inc_ref(v___y_2302_);
lean_inc(v___y_2301_);
v___x_2318_ = lean_apply_11(v_kp_2280_, v___y_2311_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2318_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2318_);
lean_dec_ref(v___x_2318_);
return _res;
}
else
{
lean_object* v___x_2319_; 
lean_inc(v___y_2309_);
lean_inc_ref(v___y_2308_);
lean_inc(v___y_2307_);
lean_inc_ref(v___y_2306_);
lean_inc(v___y_2305_);
lean_inc_ref(v___y_2304_);
lean_inc(v___y_2303_);
lean_inc_ref(v___y_2302_);
lean_inc(v___y_2301_);
v___x_2319_ = lean_apply_11(v_kp_2280_, v___y_2311_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, lean_box(0));
if (lean_ptr_tag(v___x_2319_) == 0)
{
lean_object* v_a_2320_; 
v_a_2320_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_a_2320_);
lean_dec_ref_known(v___x_2319_, 1);
return l_Lean_Meta_Grind_Action_recordIfNeeded(v___y_2292_, v_goal_2278_, v_a_2320_, v_mkTac_2277_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
}
else
{
lean_dec(v___y_2292_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2319_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2319_);
lean_dec_ref(v___x_2319_);
return _res;
}
}
}
else
{
uint8_t v_tag_2323_; 
lean_dec(v___y_2311_);
lean_dec(v___y_2292_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
v_tag_2323_ = 1;
struct lean_results_1 _res = {v___y_2315_, v_tag_2323_};
return _res;
}
}
else
{
lean_dec(v___y_2311_);
lean_dec(v___y_2292_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_goal_2278_);
return l_Lean_Meta_Grind_Action_closeWith(v_mkTac_2277_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
}
}
else
{
uint8_t v_tag_2326_; 
lean_dec(v___y_2292_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
v_tag_2326_ = 1;
struct lean_results_1 _res = {v___y_2311_, v_tag_2326_};
return _res;
}
}
}
else
{
uint8_t v_tag_2331_; 
lean_dec(v___y_2292_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_kna_2279_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
v_tag_2331_ = 1;
struct lean_results_1 _res = {v___y_2295_, v_tag_2331_};
return _res;
}
}
else
{
uint8_t v_tag_2332_; 
lean_dec_ref(v___f_2291_);
lean_dec_ref(v_kp_2280_);
lean_dec_ref(v_kna_2279_);
lean_dec_ref(v_goal_2278_);
lean_dec_ref(v_mkTac_2277_);
v_tag_2332_ = 1;
struct lean_results_1 _res = {v___y_2292_, v_tag_2332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_solverAction___boxed(lean_object* v_check_2333_, lean_object* v_mkTac_2334_, lean_object* v_goal_2335_, lean_object* v_kna_2336_, lean_object* v_kp_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_){
_start:
{
lean_object* v_res_2348_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_solverAction(v_check_2333_, v_mkTac_2334_, v_goal_2335_, v_kna_2336_, v_kp_2337_, v_a_2338_, v_a_2339_, v_a_2340_, v_a_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_);
v_res_2348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2348_, 0, _res.v0);
}
lean_dec(v_a_2346_);
lean_dec_ref(v_a_2345_);
lean_dec(v_a_2344_);
lean_dec_ref(v_a_2343_);
lean_dec(v_a_2342_);
lean_dec_ref(v_a_2341_);
lean_dec(v_a_2340_);
lean_dec_ref(v_a_2339_);
lean_dec(v_a_2338_);
return v_res_2348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mbtc___lam__0(lean_object* v_goal_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_){
_start:
{
lean_object* v___x_2360_; lean_object* v___y_2361_; uint8_t v___y_2362_; 
v___x_2360_ = lean_st_mk_ref(v_goal_2349_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mbtc(v___x_2360_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_, v___y_2358_);
v___y_2361_ = _res.v0;
v___y_2362_ = _res.v1;
}
if (v___y_2362_ == 0)
{
lean_object* v___x_2363_; lean_object* v___x_2364_; uint8_t v_tag_2365_; 
v___x_2363_ = lean_st_ref_get(v___x_2360_);
lean_dec(v___x_2360_);
v___x_2364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2364_, 0, v___y_2361_);
lean_ctor_set(v___x_2364_, 1, v___x_2363_);
v_tag_2365_ = 0;
struct lean_results_1 _res = {v___x_2364_, v_tag_2365_};
return _res;
}
else
{
uint8_t v_tag_2366_; 
lean_dec(v___x_2360_);
v_tag_2366_ = 1;
struct lean_results_1 _res = {v___y_2361_, v_tag_2366_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mbtc___lam__0___boxed(lean_object* v_goal_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v_res_2378_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mbtc___lam__0(v_goal_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v_res_2378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2378_, 0, _res.v0);
}
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec(v___y_2374_);
lean_dec_ref(v___y_2373_);
lean_dec(v___y_2372_);
lean_dec_ref(v___y_2371_);
lean_dec(v___y_2370_);
lean_dec_ref(v___y_2369_);
lean_dec(v___y_2368_);
return v_res_2378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mbtc___lam__1(lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_){
_start:
{
lean_object* v_ref_2396_; uint8_t v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; uint8_t v_tag_2403_; 
v_ref_2396_ = lean_ctor_get(v___y_2393_, 2);
v___x_2397_ = 0;
v___x_2398_ = l_Lean_SourceInfo_fromRef(v_ref_2396_, v___x_2397_);
v___x_2399_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__0));
v___x_2400_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mbtc___lam__1___closed__1));
lean_inc(v___x_2398_);
v___x_2401_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2398_);
lean_ctor_set(v___x_2401_, 1, v___x_2399_);
v___x_2402_ = l_Lean_Syntax_node1(v___x_2398_, v___x_2400_, v___x_2401_);
v_tag_2403_ = 0;
struct lean_results_1 _res = {v___x_2402_, v_tag_2403_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mbtc___lam__1___boxed(lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_){
_start:
{
lean_object* v_res_2414_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mbtc___lam__1(v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
v_res_2414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2414_, 0, _res.v0);
}
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
lean_dec(v___y_2410_);
lean_dec_ref(v___y_2409_);
lean_dec(v___y_2408_);
lean_dec_ref(v___y_2407_);
lean_dec(v___y_2406_);
lean_dec_ref(v___y_2405_);
lean_dec(v___y_2404_);
return v_res_2414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_mbtc(lean_object* v_goal_2416_, lean_object* v_kna_2417_, lean_object* v_kp_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v___f_2429_; lean_object* v___f_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; 
lean_inc_ref(v_goal_2416_);
v___f_2429_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_mbtc___lam__0___boxed), 11, 1);
lean_closure_set(v___f_2429_, 0, v_goal_2416_);
v___f_2430_ = ((lean_object*)(l_Lean_Meta_Grind_Action_mbtc___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v_a_2420_, v_a_2421_, v_a_2425_, v_a_2427_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
if (v___y_2432_ == 0)
{
lean_object* v_mvarId_2433_; lean_object* v___y_2434_; uint8_t v___y_2435_; 
v_mvarId_2433_ = lean_ctor_get(v_goal_2416_, 1);
lean_inc(v_mvarId_2433_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Action_terminalAction_spec__0___redArg(v_mvarId_2433_, v___f_2429_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
if (v___y_2435_ == 0)
{
lean_object* v_fst_2436_; uint8_t v___x_2437_; 
v_fst_2436_ = lean_ctor_get(v___y_2434_, 0);
v___x_2437_ = lean_unbox(v_fst_2436_);
if (v___x_2437_ == 0)
{
lean_object* v_snd_2438_; lean_object* v___x_2439_; 
lean_dec(v___y_2431_);
lean_dec_ref(v_kp_2418_);
lean_dec_ref(v_goal_2416_);
v_snd_2438_ = lean_ctor_get(v___y_2434_, 1);
lean_inc(v_snd_2438_);
lean_dec(v___y_2434_);
lean_inc(v_a_2427_);
lean_inc_ref(v_a_2426_);
lean_inc(v_a_2425_);
lean_inc_ref(v_a_2424_);
lean_inc(v_a_2423_);
lean_inc_ref(v_a_2422_);
lean_inc(v_a_2421_);
lean_inc_ref(v_a_2420_);
lean_inc(v_a_2419_);
v___x_2439_ = lean_apply_11(v_kna_2417_, v_snd_2438_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2439_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2439_);
lean_dec_ref(v___x_2439_);
return _res;
}
else
{
lean_object* v_snd_2440_; lean_object* v___y_2441_; uint8_t v___y_2442_; 
lean_dec_ref(v_kna_2417_);
v_snd_2440_ = lean_ctor_get(v___y_2434_, 1);
lean_inc(v_snd_2440_);
lean_dec(v___y_2434_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_2420_);
v___y_2441_ = _res.v0;
v___y_2442_ = _res.v1;
}
if (v___y_2442_ == 0)
{
uint8_t v_trace_2443_; 
v_trace_2443_ = lean_ctor_get_uint8(v___y_2441_, sizeof(void*)*19);
lean_dec(v___y_2441_);
if (v_trace_2443_ == 0)
{
lean_object* v___x_2444_; 
lean_dec(v___y_2431_);
lean_dec_ref(v_goal_2416_);
lean_inc(v_a_2427_);
lean_inc_ref(v_a_2426_);
lean_inc(v_a_2425_);
lean_inc_ref(v_a_2424_);
lean_inc(v_a_2423_);
lean_inc_ref(v_a_2422_);
lean_inc(v_a_2421_);
lean_inc_ref(v_a_2420_);
lean_inc(v_a_2419_);
v___x_2444_ = lean_apply_11(v_kp_2418_, v_snd_2440_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2444_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2444_);
lean_dec_ref(v___x_2444_);
return _res;
}
else
{
lean_object* v___x_2445_; 
lean_inc(v_a_2427_);
lean_inc_ref(v_a_2426_);
lean_inc(v_a_2425_);
lean_inc_ref(v_a_2424_);
lean_inc(v_a_2423_);
lean_inc_ref(v_a_2422_);
lean_inc(v_a_2421_);
lean_inc_ref(v_a_2420_);
lean_inc(v_a_2419_);
v___x_2445_ = lean_apply_11(v_kp_2418_, v_snd_2440_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, lean_box(0));
if (lean_ptr_tag(v___x_2445_) == 0)
{
lean_object* v_a_2446_; 
v_a_2446_ = lean_ctor_get(v___x_2445_, 0);
lean_inc(v_a_2446_);
lean_dec_ref_known(v___x_2445_, 1);
return l_Lean_Meta_Grind_Action_recordIfNeeded(v___y_2431_, v_goal_2416_, v_a_2446_, v___f_2430_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_);
}
else
{
lean_dec(v___y_2431_);
lean_dec_ref(v_goal_2416_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2445_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2445_);
lean_dec_ref(v___x_2445_);
return _res;
}
}
}
else
{
uint8_t v_tag_2449_; 
lean_dec(v_snd_2440_);
lean_dec(v___y_2431_);
lean_dec_ref(v_kp_2418_);
lean_dec_ref(v_goal_2416_);
v_tag_2449_ = 1;
struct lean_results_1 _res = {v___y_2441_, v_tag_2449_};
return _res;
}
}
}
else
{
uint8_t v_tag_2450_; 
lean_dec(v___y_2431_);
lean_dec_ref(v_kp_2418_);
lean_dec_ref(v_kna_2417_);
lean_dec_ref(v_goal_2416_);
v_tag_2450_ = 1;
struct lean_results_1 _res = {v___y_2434_, v_tag_2450_};
return _res;
}
}
else
{
uint8_t v_tag_2451_; 
lean_dec_ref(v___f_2429_);
lean_dec_ref(v_kp_2418_);
lean_dec_ref(v_kna_2417_);
lean_dec_ref(v_goal_2416_);
v_tag_2451_ = 1;
struct lean_results_1 _res = {v___y_2431_, v_tag_2451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_mbtc___boxed(lean_object* v_goal_2452_, lean_object* v_kna_2453_, lean_object* v_kp_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
lean_object* v_res_2465_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mbtc(v_goal_2452_, v_kna_2453_, v_kp_2454_, v_a_2455_, v_a_2456_, v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_);
v_res_2465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2465_, 0, _res.v0);
}
lean_dec(v_a_2463_);
lean_dec_ref(v_a_2462_);
lean_dec(v_a_2461_);
lean_dec_ref(v_a_2460_);
lean_dec(v_a_2459_);
lean_dec_ref(v_a_2458_);
lean_dec(v_a_2457_);
lean_dec_ref(v_a_2456_);
lean_dec(v_a_2455_);
return v_res_2465_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Action(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Action(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Action(builtin);
}
#ifdef __cplusplus
}
#endif
