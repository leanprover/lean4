// Lean compiler output
// Module: Lean.Elab.Parallel
// Imports: public import Lean.Elab.Task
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
lean_object* l_IO_waitAny_x27___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_SavedState_restore___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_unzipTR___redArg(lean_object*);
struct lean_results_1 l_Lean_Core_CoreM_asTask___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_saveState___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_MetaM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_TacticM_asTask___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_TermElabM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_saveState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_MetaM_asTask___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Core_CoreM_asTask_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterWithCancel___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterWithCancel(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedyWithCancel(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedyWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedy___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedy___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedy(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Core_CoreM_parFirst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "All parallel tasks failed"};
static const lean_object* l_Lean_Core_CoreM_parFirst___redArg___closed__0 = (const lean_object*)&l_Lean_Core_CoreM_parFirst___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Core_CoreM_parFirst___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_CoreM_parFirst___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parFirst___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parFirst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parFirst(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parFirst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterWithCancel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterWithCancel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedyWithCancel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedyWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedy___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedy___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parFirst___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parFirst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parFirst(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parFirst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterWithCancel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedy___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedy___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parFirst___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parFirst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parFirst(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parFirst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterWithCancel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedy___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedy___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parFirst___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parFirst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parFirst(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parFirst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0(lean_object* v_it_1_){
_start:
{
if (!lean_is_scalar(v_it_1_))
{
lean_object* v___x_4_; lean_object* v_fst_5_; lean_object* v_snd_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_13_; 
v___x_4_ = l_IO_waitAny_x27___redArg(v_it_1_);
v_fst_5_ = lean_ctor_get(v___x_4_, 0);
v_snd_6_ = lean_ctor_get(v___x_4_, 1);
v_isSharedCheck_13_ = !lean_is_exclusive(v___x_4_);
if (v_isSharedCheck_13_ == 0)
{
v___x_8_ = v___x_4_;
v_isShared_9_ = v_isSharedCheck_13_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_snd_6_);
lean_inc(v_fst_5_);
lean_dec(v___x_4_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_13_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v___x_11_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 1, v_fst_5_);
lean_ctor_set(v___x_8_, 0, v_snd_6_);
v___x_11_ = v___x_8_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v_snd_6_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v_fst_5_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
return v___x_11_;
}
}
}
else
{
lean_object* v___x_3_; 
v___x_3_ = lean_box(2);
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0___boxed(lean_object* v_it_14_, lean_object* v___y_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0(v_it_14_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg(){
_start:
{
lean_object* v___f_19_; 
v___f_19_ = ((lean_object*)(l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___closed__0));
return v___f_19_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___boxed(lean_object* v___dummy_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg();
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO(lean_object* v_00_u03b1_22_){
_start:
{
lean_object* v___f_23_; 
v___f_23_ = ((lean_object*)(l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___closed__0));
return v___f_23_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks___redArg(lean_object* v_tasks_24_){
_start:
{
lean_inc(v_tasks_24_);
return v_tasks_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks___redArg___boxed(lean_object* v_tasks_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l___private_Lean_Elab_Parallel_0__IO_iterTasks___redArg(v_tasks_25_);
lean_dec(v_tasks_25_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks(lean_object* v_00_u03b1_27_, lean_object* v_tasks_28_){
_start:
{
lean_inc(v_tasks_28_);
return v_tasks_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Parallel_0__IO_iterTasks___boxed(lean_object* v_00_u03b1_29_, lean_object* v_tasks_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l___private_Lean_Elab_Parallel_0__IO_iterTasks(v_00_u03b1_29_, v_tasks_30_);
lean_dec(v_tasks_30_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg(lean_object* v_x_32_, lean_object* v_x_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
if (!lean_is_scalar(v_x_32_))
{
lean_object* v_head_39_; lean_object* v_tail_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_52_; 
v_head_39_ = lean_ctor_get(v_x_32_, 0);
v_tail_40_ = lean_ctor_get(v_x_32_, 1);
v_isSharedCheck_52_ = !lean_is_exclusive(v_x_32_);
if (v_isSharedCheck_52_ == 0)
{
v___x_42_ = v_x_32_;
v_isShared_43_ = v_isSharedCheck_52_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_tail_40_);
lean_inc(v_head_39_);
lean_dec(v_x_32_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_52_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___y_44_; uint8_t v___y_45_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask___redArg(v_head_39_, v___y_34_, v___y_35_);
v___y_44_ = _res.v0;
v___y_45_ = _res.v1;
}
if (v___y_45_ == 0)
{
lean_object* v___x_47_; 
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 1, v_x_33_);
lean_ctor_set(v___x_42_, 0, v___y_44_);
v___x_47_ = v___x_42_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v___y_44_);
lean_ctor_set(v_reuseFailAlloc_50_, 1, v_x_33_);
v___x_47_ = v_reuseFailAlloc_50_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
v_x_32_ = v_tail_40_;
v_x_33_ = v___x_47_;
goto _start;
}
}
else
{
uint8_t v_tag_51_; 
lean_del_object(v___x_42_);
lean_dec(v_tail_40_);
lean_dec(v_x_33_);
v_tag_51_ = 1;
struct lean_results_1 _res = {v___y_44_, v_tag_51_};
return _res;
}
}
}
else
{
lean_object* v___x_37_; uint8_t v_tag_38_; 
v___x_37_ = l_List_reverse___redArg(v_x_33_);
v_tag_38_ = 0;
struct lean_results_1 _res = {v___x_37_, v_tag_38_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg___boxed(lean_object* v_x_53_, lean_object* v_x_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg(v_x_53_, v_x_54_, v___y_55_, v___y_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1(lean_object* v_as_59_){
_start:
{
if (!lean_is_scalar(v_as_59_))
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v___x_64_; 
v_head_62_ = lean_ctor_get(v_as_59_, 0);
lean_inc(v_head_62_);
v_tail_63_ = lean_ctor_get(v_as_59_, 1);
lean_inc(v_tail_63_);
lean_dec_ref_known(v_as_59_, 2);
v___x_64_ = lean_apply_1(v_head_62_, lean_box(0));
v_as_59_ = v_tail_63_;
goto _start;
}
else
{
lean_object* v___x_61_; 
v___x_61_ = lean_box(0);
return v___x_61_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed(lean_object* v_as_66_, lean_object* v___y_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1(v_as_66_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterWithCancel___redArg(lean_object* v_jobs_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v___x_73_; lean_object* v___y_74_; uint8_t v___y_75_; 
v___x_73_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg(v_jobs_69_, v___x_73_, v_a_70_, v_a_71_);
v___y_74_ = _res.v0;
v___y_75_ = _res.v1;
}
if (v___y_75_ == 0)
{
lean_object* v___x_76_; lean_object* v_fst_77_; lean_object* v_snd_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_87_; 
v___x_76_ = l_List_unzipTR___redArg(v___y_74_);
v_fst_77_ = lean_ctor_get(v___x_76_, 0);
v_snd_78_ = lean_ctor_get(v___x_76_, 1);
v_isSharedCheck_87_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_87_ == 0)
{
v___x_80_ = v___x_76_;
v_isShared_81_ = v_isSharedCheck_87_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_snd_78_);
lean_inc(v_fst_77_);
lean_dec(v___x_76_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_87_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_82_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_82_, 0, v_fst_77_);
if (v_isShared_81_ == 0)
{
lean_ctor_set(v___x_80_, 0, v___x_82_);
v___x_84_ = v___x_80_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v___x_82_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v_snd_78_);
v___x_84_ = v_reuseFailAlloc_86_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
uint8_t v_tag_85_; 
v_tag_85_ = 0;
struct lean_results_1 _res = {v___x_84_, v_tag_85_};
return _res;
}
}
}
else
{
uint8_t v_tag_88_; 
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_74_, v_tag_88_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterWithCancel___redArg___boxed(lean_object* v_jobs_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterWithCancel___redArg(v_jobs_89_, v_a_90_, v_a_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterWithCancel(lean_object* v_00_u03b1_94_, lean_object* v_jobs_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
return l_Lean_Core_CoreM_parIterWithCancel___redArg(v_jobs_95_, v_a_96_, v_a_97_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterWithCancel___boxed(lean_object* v_00_u03b1_101_, lean_object* v_jobs_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v_res_106_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterWithCancel(v_00_u03b1_101_, v_jobs_102_, v_a_103_, v_a_104_);
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0(lean_object* v_00_u03b1_107_, lean_object* v_x_108_, lean_object* v_x_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
return l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg(v_x_108_, v_x_109_, v___y_110_, v___y_111_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___boxed(lean_object* v_00_u03b1_115_, lean_object* v_x_116_, lean_object* v_x_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v_res_121_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0(v_00_u03b1_115_, v_x_116_, v_x_117_, v___y_118_, v___y_119_);
v_res_121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_121_, 0, _res.v0);
}
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
return v_res_121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIter___redArg(lean_object* v_jobs_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v___y_126_; uint8_t v___y_127_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterWithCancel___redArg(v_jobs_122_, v_a_123_, v_a_124_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
if (v___y_127_ == 0)
{
lean_object* v_snd_128_; uint8_t v_tag_129_; 
v_snd_128_ = lean_ctor_get(v___y_126_, 1);
lean_inc(v_snd_128_);
lean_dec(v___y_126_);
v_tag_129_ = 0;
struct lean_results_1 _res = {v_snd_128_, v_tag_129_};
return _res;
}
else
{
uint8_t v_tag_130_; 
v_tag_130_ = 1;
struct lean_results_1 _res = {v___y_126_, v_tag_130_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIter___redArg___boxed(lean_object* v_jobs_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIter___redArg(v_jobs_131_, v_a_132_, v_a_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v_a_133_);
lean_dec_ref(v_a_132_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIter(lean_object* v_00_u03b1_136_, lean_object* v_jobs_137_, lean_object* v_a_138_, lean_object* v_a_139_){
_start:
{
return l_Lean_Core_CoreM_parIter___redArg(v_jobs_137_, v_a_138_, v_a_139_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIter___boxed(lean_object* v_00_u03b1_143_, lean_object* v_jobs_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIter(v_00_u03b1_143_, v_jobs_144_, v_a_145_, v_a_146_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
lean_dec(v_a_146_);
lean_dec_ref(v_a_145_);
return v_res_148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg(lean_object* v_jobs_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v___x_153_; lean_object* v___y_154_; uint8_t v___y_155_; 
v___x_153_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg(v_jobs_149_, v___x_153_, v_a_150_, v_a_151_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
if (v___y_155_ == 0)
{
lean_object* v___x_156_; lean_object* v_fst_157_; lean_object* v_snd_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_167_; 
v___x_156_ = l_List_unzipTR___redArg(v___y_154_);
v_fst_157_ = lean_ctor_get(v___x_156_, 0);
v_snd_158_ = lean_ctor_get(v___x_156_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_156_);
if (v_isSharedCheck_167_ == 0)
{
v___x_160_ = v___x_156_;
v_isShared_161_ = v_isSharedCheck_167_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_snd_158_);
lean_inc(v_fst_157_);
lean_dec(v___x_156_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_167_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v___x_162_; lean_object* v___x_164_; 
v___x_162_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_162_, 0, v_fst_157_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 0, v___x_162_);
v___x_164_ = v___x_160_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_162_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_snd_158_);
v___x_164_ = v_reuseFailAlloc_166_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
uint8_t v_tag_165_; 
v_tag_165_ = 0;
struct lean_results_1 _res = {v___x_164_, v_tag_165_};
return _res;
}
}
}
else
{
uint8_t v_tag_168_; 
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_154_, v_tag_168_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg___boxed(lean_object* v_jobs_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg(v_jobs_169_, v_a_170_, v_a_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
return v_res_173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedyWithCancel(lean_object* v_00_u03b1_174_, lean_object* v_jobs_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
return l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg(v_jobs_175_, v_a_176_, v_a_177_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedyWithCancel___boxed(lean_object* v_00_u03b1_181_, lean_object* v_jobs_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterGreedyWithCancel(v_00_u03b1_181_, v_jobs_182_, v_a_183_, v_a_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedy___redArg(lean_object* v_jobs_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___y_191_; uint8_t v___y_192_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg(v_jobs_187_, v_a_188_, v_a_189_);
v___y_191_ = _res.v0;
v___y_192_ = _res.v1;
}
if (v___y_192_ == 0)
{
lean_object* v_snd_193_; uint8_t v_tag_194_; 
v_snd_193_ = lean_ctor_get(v___y_191_, 1);
lean_inc(v_snd_193_);
lean_dec(v___y_191_);
v_tag_194_ = 0;
struct lean_results_1 _res = {v_snd_193_, v_tag_194_};
return _res;
}
else
{
uint8_t v_tag_195_; 
v_tag_195_ = 1;
struct lean_results_1 _res = {v___y_191_, v_tag_195_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedy___redArg___boxed(lean_object* v_jobs_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterGreedy___redArg(v_jobs_196_, v_a_197_, v_a_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
return v_res_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parIterGreedy(lean_object* v_00_u03b1_201_, lean_object* v_jobs_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
return l_Lean_Core_CoreM_parIterGreedy___redArg(v_jobs_202_, v_a_203_, v_a_204_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parIterGreedy___boxed(lean_object* v_00_u03b1_208_, lean_object* v_jobs_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterGreedy(v_00_u03b1_208_, v_jobs_209_, v_a_210_, v_a_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg(lean_object* v_as_x27_214_, lean_object* v_b_215_, lean_object* v___y_216_, lean_object* v___y_217_){
_start:
{
if (!lean_is_scalar(v_as_x27_214_))
{
lean_object* v_head_220_; lean_object* v_tail_221_; lean_object* v_a_223_; lean_object* v_a_228_; lean_object* v___x_1382__overap_234_; lean_object* v___x_235_; 
v_head_220_ = lean_ctor_get(v_as_x27_214_, 0);
v_tail_221_ = lean_ctor_get(v_as_x27_214_, 1);
lean_inc(v_head_220_);
v___x_1382__overap_234_ = lean_task_get_own(v_head_220_);
lean_inc(v___y_217_);
lean_inc_ref(v___y_216_);
v___x_235_ = lean_apply_3(v___x_1382__overap_234_, v___y_216_, v___y_217_, lean_box(0));
if (lean_ptr_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_246_; 
v_a_236_ = lean_ctor_get(v___x_235_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_246_ == 0)
{
v___x_238_ = v___x_235_;
v_isShared_239_ = v_isSharedCheck_246_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_a_236_);
lean_dec(v___x_235_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_246_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___y_240_; uint8_t v___y_241_; 
{
struct lean_results_1 _res = l_Lean_Core_saveState___redArg(v___y_217_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
lean_object* v___x_242_; lean_object* v___x_244_; 
v___x_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_242_, 0, v_a_236_);
lean_ctor_set(v___x_242_, 1, v___y_240_);
if (v_isShared_239_ == 0)
{
lean_ctor_set_tag(v___x_238_, 1);
lean_ctor_set(v___x_238_, 0, v___x_242_);
v___x_244_ = v___x_238_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
v_a_223_ = v___x_244_;
goto v___jp_222_;
}
}
else
{
lean_del_object(v___x_238_);
lean_dec(v_a_236_);
v_a_228_ = v___y_240_;
goto v___jp_227_;
}
}
}
else
{
lean_object* v_a_247_; 
v_a_247_ = lean_ctor_get(v___x_235_, 0);
lean_inc(v_a_247_);
lean_dec_ref_known(v___x_235_, 1);
v_a_228_ = v_a_247_;
goto v___jp_227_;
}
v___jp_222_:
{
lean_object* v___x_224_; 
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v_a_223_);
lean_ctor_set(v___x_224_, 1, v_b_215_);
v_as_x27_214_ = v_tail_221_;
v_b_215_ = v___x_224_;
goto _start;
}
v___jp_227_:
{
uint8_t v___x_229_; 
v___x_229_ = l_Lean_Exception_isInterrupt(v_a_228_);
if (v___x_229_ == 0)
{
uint8_t v___x_230_; 
lean_inc_ref(v_a_228_);
v___x_230_ = l_Lean_Exception_isRuntime(v_a_228_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; 
v___x_231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_231_, 0, v_a_228_);
v_a_223_ = v___x_231_;
goto v___jp_222_;
}
else
{
uint8_t v_tag_232_; 
lean_dec(v_b_215_);
v_tag_232_ = 1;
struct lean_results_1 _res = {v_a_228_, v_tag_232_};
return _res;
}
}
else
{
uint8_t v_tag_233_; 
lean_dec(v_b_215_);
v_tag_233_ = 1;
struct lean_results_1 _res = {v_a_228_, v_tag_233_};
return _res;
}
}
}
else
{
uint8_t v_tag_219_; 
v_tag_219_ = 0;
struct lean_results_1 _res = {v_b_215_, v_tag_219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg___boxed(lean_object* v_as_x27_248_, lean_object* v_b_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg(v_as_x27_248_, v_b_249_, v___y_250_, v___y_251_);
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
lean_dec(v_as_x27_248_);
return v_res_253_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg(lean_object* v_x_254_, lean_object* v_x_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
if (!lean_is_scalar(v_x_254_))
{
lean_object* v_head_261_; lean_object* v_tail_262_; lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_274_; 
v_head_261_ = lean_ctor_get(v_x_254_, 0);
v_tail_262_ = lean_ctor_get(v_x_254_, 1);
v_isSharedCheck_274_ = !lean_is_exclusive(v_x_254_);
if (v_isSharedCheck_274_ == 0)
{
v___x_264_ = v_x_254_;
v_isShared_265_ = v_isSharedCheck_274_;
goto v_resetjp_263_;
}
else
{
lean_inc(v_tail_262_);
lean_inc(v_head_261_);
lean_dec(v_x_254_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_274_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v___y_266_; uint8_t v___y_267_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_asTask_x27___redArg(v_head_261_, v___y_256_, v___y_257_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v___x_269_; 
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 1, v_x_255_);
lean_ctor_set(v___x_264_, 0, v___y_266_);
v___x_269_ = v___x_264_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___y_266_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_x_255_);
v___x_269_ = v_reuseFailAlloc_272_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
v_x_254_ = v_tail_262_;
v_x_255_ = v___x_269_;
goto _start;
}
}
else
{
uint8_t v_tag_273_; 
lean_del_object(v___x_264_);
lean_dec(v_tail_262_);
lean_dec(v_x_255_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_273_};
return _res;
}
}
}
else
{
lean_object* v___x_259_; uint8_t v_tag_260_; 
v___x_259_ = l_List_reverse___redArg(v_x_255_);
v_tag_260_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg___boxed(lean_object* v_x_275_, lean_object* v_x_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg(v_x_275_, v_x_276_, v___y_277_, v___y_278_);
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
return v_res_280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par___redArg(lean_object* v_jobs_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___y_287_; uint8_t v___y_288_; 
v___x_285_ = lean_st_ref_get(v_a_283_);
v___x_286_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg(v_jobs_281_, v___x_286_, v_a_282_, v_a_283_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
if (v___y_288_ == 0)
{
lean_object* v___y_289_; uint8_t v___y_290_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg(v___y_287_, v___x_286_, v_a_282_, v_a_283_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
lean_dec(v___y_287_);
if (v___y_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v_tag_293_; 
v___x_291_ = lean_st_ref_swap(v_a_283_, v___x_285_);
lean_dec(v___x_291_);
v___x_292_ = l_List_reverse___redArg(v___y_289_);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
else
{
lean_dec(v___x_285_);
struct lean_results_1 _res = {v___y_289_, v___y_290_};
return _res;
}
}
else
{
uint8_t v_tag_294_; 
lean_dec(v___x_285_);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___y_287_, v_tag_294_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par___redArg___boxed(lean_object* v_jobs_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_par___redArg(v_jobs_295_, v_a_296_, v_a_297_);
v_res_299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_299_, 0, _res.v0);
}
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
return v_res_299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par(lean_object* v_00_u03b1_300_, lean_object* v_jobs_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
return l_Lean_Core_CoreM_par___redArg(v_jobs_301_, v_a_302_, v_a_303_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par___boxed(lean_object* v_00_u03b1_307_, lean_object* v_jobs_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_par(v_00_u03b1_307_, v_jobs_308_, v_a_309_, v_a_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0(lean_object* v_00_u03b1_313_, lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
return l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg(v_x_314_, v_x_315_, v___y_316_, v___y_317_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___boxed(lean_object* v_00_u03b1_321_, lean_object* v_x_322_, lean_object* v_x_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0(v_00_u03b1_321_, v_x_322_, v_x_323_, v___y_324_, v___y_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1(lean_object* v_00_u03b1_328_, lean_object* v_as_329_, lean_object* v_as_x27_330_, lean_object* v_b_331_, lean_object* v_a_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg(v_as_x27_330_, v_b_331_, v___y_333_, v___y_334_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___boxed(lean_object* v_00_u03b1_338_, lean_object* v_as_339_, lean_object* v_as_x27_340_, lean_object* v_b_341_, lean_object* v_a_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1(v_00_u03b1_338_, v_as_339_, v_as_x27_340_, v_b_341_, v_a_342_, v___y_343_, v___y_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v_as_x27_340_);
lean_dec(v_as_339_);
return v_res_346_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg(lean_object* v_as_x27_347_, lean_object* v_b_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
if (!lean_is_scalar(v_as_x27_347_))
{
lean_object* v_head_353_; lean_object* v_tail_354_; lean_object* v___x_1121__overap_355_; lean_object* v___x_356_; 
v_head_353_ = lean_ctor_get(v_as_x27_347_, 0);
v_tail_354_ = lean_ctor_get(v_as_x27_347_, 1);
lean_inc(v_head_353_);
v___x_1121__overap_355_ = lean_task_get_own(v_head_353_);
lean_inc(v___y_350_);
lean_inc_ref(v___y_349_);
v___x_356_ = lean_apply_3(v___x_1121__overap_355_, v___y_349_, v___y_350_, lean_box(0));
if (lean_ptr_tag(v___x_356_) == 0)
{
lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_367_; 
v_a_357_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_367_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_367_ == 0)
{
v___x_359_ = v___x_356_;
v_isShared_360_ = v_isSharedCheck_367_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_dec(v___x_356_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_367_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
lean_ctor_set_tag(v___x_359_, 1);
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v_a_357_);
v___x_362_ = v_reuseFailAlloc_366_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
lean_object* v___x_363_; 
v___x_363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_362_);
lean_ctor_set(v___x_363_, 1, v_b_348_);
v_as_x27_347_ = v_tail_354_;
v_b_348_ = v___x_363_;
goto _start;
}
}
}
else
{
lean_object* v_a_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_382_; 
v_a_368_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_382_ == 0)
{
v___x_370_ = v___x_356_;
v_isShared_371_ = v_isSharedCheck_382_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_a_368_);
lean_dec(v___x_356_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_382_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
uint8_t v___x_372_; 
v___x_372_ = l_Lean_Exception_isInterrupt(v_a_368_);
if (v___x_372_ == 0)
{
uint8_t v___x_373_; 
lean_inc(v_a_368_);
v___x_373_ = l_Lean_Exception_isRuntime(v_a_368_);
if (v___x_373_ == 0)
{
lean_object* v___x_375_; 
if (v_isShared_371_ == 0)
{
lean_ctor_set_tag(v___x_370_, 0);
v___x_375_ = v___x_370_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_a_368_);
v___x_375_ = v_reuseFailAlloc_379_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_376_; 
v___x_376_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
lean_ctor_set(v___x_376_, 1, v_b_348_);
v_as_x27_347_ = v_tail_354_;
v_b_348_ = v___x_376_;
goto _start;
}
}
else
{
uint8_t v_tag_380_; 
lean_del_object(v___x_370_);
lean_dec(v_b_348_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v_a_368_, v_tag_380_};
return _res;
}
}
else
{
uint8_t v_tag_381_; 
lean_del_object(v___x_370_);
lean_dec(v_b_348_);
v_tag_381_ = 1;
struct lean_results_1 _res = {v_a_368_, v_tag_381_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_352_; 
v_tag_352_ = 0;
struct lean_results_1 _res = {v_b_348_, v_tag_352_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg___boxed(lean_object* v_as_x27_383_, lean_object* v_b_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v_res_388_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg(v_as_x27_383_, v_b_384_, v___y_385_, v___y_386_);
v_res_388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_388_, 0, _res.v0);
}
lean_dec(v___y_386_);
lean_dec_ref(v___y_385_);
lean_dec(v_as_x27_383_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par_x27___redArg(lean_object* v_jobs_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___y_395_; uint8_t v___y_396_; 
v___x_393_ = lean_st_ref_get(v_a_391_);
v___x_394_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg(v_jobs_389_, v___x_394_, v_a_390_, v_a_391_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
if (v___y_396_ == 0)
{
lean_object* v___y_397_; uint8_t v___y_398_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg(v___y_395_, v___x_394_, v_a_390_, v_a_391_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
lean_dec(v___y_395_);
if (v___y_398_ == 0)
{
lean_object* v___x_399_; lean_object* v___x_400_; uint8_t v_tag_401_; 
v___x_399_ = lean_st_ref_swap(v_a_391_, v___x_393_);
lean_dec(v___x_399_);
v___x_400_ = l_List_reverse___redArg(v___y_397_);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
else
{
lean_dec(v___x_393_);
struct lean_results_1 _res = {v___y_397_, v___y_398_};
return _res;
}
}
else
{
uint8_t v_tag_402_; 
lean_dec(v___x_393_);
v_tag_402_ = 1;
struct lean_results_1 _res = {v___y_395_, v_tag_402_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par_x27___redArg___boxed(lean_object* v_jobs_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_par_x27___redArg(v_jobs_403_, v_a_404_, v_a_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_par_x27(lean_object* v_00_u03b1_408_, lean_object* v_jobs_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
return l_Lean_Core_CoreM_par_x27___redArg(v_jobs_409_, v_a_410_, v_a_411_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_par_x27___boxed(lean_object* v_00_u03b1_415_, lean_object* v_jobs_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_par_x27(v_00_u03b1_415_, v_jobs_416_, v_a_417_, v_a_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec(v_a_418_);
lean_dec_ref(v_a_417_);
return v_res_420_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0(lean_object* v_00_u03b1_421_, lean_object* v_as_422_, lean_object* v_as_x27_423_, lean_object* v_b_424_, lean_object* v_a_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg(v_as_x27_423_, v_b_424_, v___y_426_, v___y_427_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___boxed(lean_object* v_00_u03b1_431_, lean_object* v_as_432_, lean_object* v_as_x27_433_, lean_object* v_b_434_, lean_object* v_a_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0(v_00_u03b1_431_, v_as_432_, v_as_x27_433_, v_b_434_, v_a_435_, v___y_436_, v___y_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v_as_x27_433_);
lean_dec(v_as_432_);
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0(lean_object* v_a_440_, lean_object* v___x_441_, lean_object* v_____r_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v_tag_449_; 
v___x_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_446_, 0, v_a_440_);
v___x_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
lean_ctor_set(v___x_447_, 1, v___x_441_);
v___x_448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
v_tag_449_ = 0;
struct lean_results_1 _res = {v___x_448_, v_tag_449_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0___boxed(lean_object* v_a_450_, lean_object* v___x_451_, lean_object* v_____r_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v_res_456_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0(v_a_450_, v___x_451_, v_____r_452_, v___y_453_, v___y_454_);
v_res_456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_456_, 0, _res.v0);
}
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg(uint8_t v_cancel_460_, lean_object* v_fst_461_, lean_object* v_a_462_, lean_object* v_b_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
if (!lean_is_scalar(v_a_462_))
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v_fst_471_; lean_object* v_snd_472_; lean_object* v___y_474_; lean_object* v___x_483_; 
lean_dec_ref(v_b_463_);
v___x_468_ = lean_box(0);
v___x_469_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
v___x_470_ = l_IO_waitAny_x27___redArg(v_a_462_);
v_fst_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_fst_471_);
v_snd_472_ = lean_ctor_get(v___x_470_, 1);
lean_inc(v_snd_472_);
lean_dec_ref(v___x_470_);
lean_inc(v___y_465_);
lean_inc_ref(v___y_464_);
v___x_483_ = lean_apply_3(v_fst_471_, v___y_464_, v___y_465_, lean_box(0));
if (lean_ptr_tag(v___x_483_) == 0)
{
if (v_cancel_460_ == 0)
{
lean_object* v_a_484_; lean_object* v___x_485_; 
v_a_484_ = lean_ctor_get(v___x_483_, 0);
lean_inc(v_a_484_);
lean_dec_ref_known(v___x_483_, 1);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0(v_a_484_, v___x_468_, v___x_468_, v___y_464_, v___y_465_);
v___x_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_485_, 0, _res.v0);
}
v___y_474_ = v___x_485_;
goto v___jp_473_;
}
else
{
lean_object* v_a_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v_a_486_ = lean_ctor_get(v___x_483_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_483_, 1);
lean_inc_ref(v_fst_461_);
v___x_487_ = lean_apply_1(v_fst_461_, lean_box(0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___lam__0(v_a_486_, v___x_468_, v___x_487_, v___y_464_, v___y_465_);
v___x_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_488_, 0, _res.v0);
}
v___y_474_ = v___x_488_;
goto v___jp_473_;
}
}
else
{
lean_object* v_a_489_; uint8_t v___x_490_; 
v_a_489_ = lean_ctor_get(v___x_483_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_483_, 1);
v___x_490_ = l_Lean_Exception_isInterrupt(v_a_489_);
if (v___x_490_ == 0)
{
uint8_t v___x_491_; 
lean_inc(v_a_489_);
v___x_491_ = l_Lean_Exception_isRuntime(v_a_489_);
if (v___x_491_ == 0)
{
lean_dec(v_a_489_);
v_a_462_ = v_snd_472_;
v_b_463_ = v___x_469_;
goto _start;
}
else
{
uint8_t v_tag_494_; 
lean_dec(v_snd_472_);
lean_dec_ref(v_fst_461_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v_a_489_, v_tag_494_};
return _res;
}
}
else
{
uint8_t v_tag_495_; 
lean_dec(v_snd_472_);
lean_dec_ref(v_fst_461_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v_a_489_, v_tag_495_};
return _res;
}
}
v___jp_473_:
{
if (lean_ptr_tag(v___y_474_) == 0)
{
lean_object* v_a_475_; 
v_a_475_ = lean_ctor_get(v___y_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___y_474_, 1);
if (lean_obj_tag(v_a_475_) == 0)
{
lean_object* v_a_476_; uint8_t v_tag_477_; 
lean_dec(v_snd_472_);
lean_dec_ref(v_fst_461_);
v_a_476_ = lean_ctor_get(v_a_475_, 0);
lean_inc(v_a_476_);
lean_dec_ref_known(v_a_475_, 1);
v_tag_477_ = 0;
struct lean_results_1 _res = {v_a_476_, v_tag_477_};
return _res;
}
else
{
lean_object* v_a_478_; 
v_a_478_ = lean_ctor_get(v_a_475_, 0);
lean_inc(v_a_478_);
lean_dec_ref_known(v_a_475_, 1);
v_a_462_ = v_snd_472_;
v_b_463_ = v_a_478_;
goto _start;
}
}
else
{
lean_object* v_a_481_; uint8_t v_tag_482_; 
lean_dec(v_snd_472_);
lean_dec_ref(v_fst_461_);
v_a_481_ = lean_ctor_get(v___y_474_, 0);
lean_inc(v_a_481_);
lean_dec_ref_known(v___y_474_, 1);
v_tag_482_ = 1;
struct lean_results_1 _res = {v_a_481_, v_tag_482_};
return _res;
}
}
}
else
{
uint8_t v_tag_467_; 
lean_dec_ref(v_fst_461_);
v_tag_467_ = 0;
struct lean_results_1 _res = {v_b_463_, v_tag_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___boxed(lean_object* v_cancel_496_, lean_object* v_fst_497_, lean_object* v_a_498_, lean_object* v_b_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
uint8_t v_cancel_boxed_503_; lean_object* v_res_504_; 
v_cancel_boxed_503_ = lean_unbox(v_cancel_496_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg(v_cancel_boxed_503_, v_fst_497_, v_a_498_, v_b_499_, v___y_500_, v___y_501_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
return v_res_504_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_505_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__0);
v___x_507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__2(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_508_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1);
v___x_509_ = lean_unsigned_to_nat(0u);
v___x_510_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
lean_ctor_set(v___x_510_, 1, v___x_509_);
lean_ctor_set(v___x_510_, 2, v___x_509_);
lean_ctor_set(v___x_510_, 3, v___x_509_);
lean_ctor_set(v___x_510_, 4, v___x_508_);
lean_ctor_set(v___x_510_, 5, v___x_508_);
lean_ctor_set(v___x_510_, 6, v___x_508_);
lean_ctor_set(v___x_510_, 7, v___x_508_);
lean_ctor_set(v___x_510_, 8, v___x_508_);
lean_ctor_set(v___x_510_, 9, v___x_508_);
lean_ctor_set(v___x_510_, 10, v___x_508_);
return v___x_510_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__3(void){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_511_ = lean_unsigned_to_nat(32u);
v___x_512_ = lean_mk_empty_array_with_capacity(v___x_511_);
v___x_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
return v___x_513_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__4(void){
_start:
{
size_t v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_514_ = ((size_t)5ULL);
v___x_515_ = lean_unsigned_to_nat(0u);
v___x_516_ = lean_unsigned_to_nat(32u);
v___x_517_ = lean_mk_empty_array_with_capacity(v___x_516_);
v___x_518_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__3);
v___x_519_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_519_, 0, v___x_518_);
lean_ctor_set(v___x_519_, 1, v___x_517_);
lean_ctor_set(v___x_519_, 2, v___x_515_);
lean_ctor_set(v___x_519_, 3, v___x_515_);
lean_ctor_set_usize(v___x_519_, 4, v___x_514_);
return v___x_519_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__5(void){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_520_ = lean_box(1);
v___x_521_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__4);
v___x_522_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__1);
v___x_523_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
lean_ctor_set(v___x_523_, 1, v___x_521_);
lean_ctor_set(v___x_523_, 2, v___x_520_);
return v___x_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1(lean_object* v_msgData_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
lean_object* v___x_528_; lean_object* v_toCold_529_; lean_object* v_env_530_; lean_object* v_options_531_; uint8_t v___x_532_; lean_object* v_env_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v_tag_538_; 
v___x_528_ = lean_st_ref_get(v___y_526_);
v_toCold_529_ = lean_ctor_get(v___y_525_, 0);
v_env_530_ = lean_ctor_get(v___x_528_, 0);
lean_inc_ref(v_env_530_);
lean_dec(v___x_528_);
v_options_531_ = lean_ctor_get(v_toCold_529_, 2);
v___x_532_ = 0;
v_env_533_ = l_Lean_Environment_setRecordingDeps(v_env_530_, v___x_532_);
v___x_534_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__2);
v___x_535_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___closed__5);
lean_inc_ref(v_options_531_);
v___x_536_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_536_, 0, v_env_533_);
lean_ctor_set(v___x_536_, 1, v___x_534_);
lean_ctor_set(v___x_536_, 2, v___x_535_);
lean_ctor_set(v___x_536_, 3, v_options_531_);
v___x_537_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_537_, 0, v___x_536_);
lean_ctor_set(v___x_537_, 1, v_msgData_524_);
v_tag_538_ = 0;
struct lean_results_1 _res = {v___x_537_, v_tag_538_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1___boxed(lean_object* v_msgData_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1(v_msgData_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg(lean_object* v_msg_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_ref_548_; lean_object* v___y_549_; uint8_t v___y_550_; lean_object* v___x_551_; uint8_t v_tag_552_; 
v_ref_548_ = lean_ctor_get(v___y_545_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1_spec__1(v_msg_544_, v___y_545_, v___y_546_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
lean_inc(v_ref_548_);
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v_ref_548_);
lean_ctor_set(v___x_551_, 1, v___y_549_);
v_tag_552_ = 1;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg___boxed(lean_object* v_msg_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v_res_557_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg(v_msg_553_, v___y_554_, v___y_555_);
v_res_557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_557_, 0, _res.v0);
}
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
return v_res_557_;
}
}
static lean_object* _init_l_Lean_Core_CoreM_parFirst___redArg___closed__1(void){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = ((lean_object*)(l_Lean_Core_CoreM_parFirst___redArg___closed__0));
v___x_560_ = l_Lean_stringToMessageData(v___x_559_);
return v___x_560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parFirst___redArg(lean_object* v_jobs_561_, uint8_t v_cancel_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v___y_566_; uint8_t v___y_567_; 
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg(v_jobs_561_, v_a_563_, v_a_564_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
lean_object* v_fst_568_; lean_object* v_snd_569_; lean_object* v___x_570_; lean_object* v___y_571_; uint8_t v___y_572_; 
v_fst_568_ = lean_ctor_get(v___y_566_, 0);
lean_inc(v_fst_568_);
v_snd_569_ = lean_ctor_get(v___y_566_, 1);
lean_inc(v_snd_569_);
lean_dec(v___y_566_);
v___x_570_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg(v_cancel_562_, v_fst_568_, v_snd_569_, v___x_570_, v_a_563_, v_a_564_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
lean_object* v_fst_573_; 
v_fst_573_ = lean_ctor_get(v___y_571_, 0);
lean_inc(v_fst_573_);
lean_dec(v___y_571_);
if (!lean_is_scalar(v_fst_573_))
{
lean_object* v_val_577_; uint8_t v_tag_578_; 
v_val_577_ = lean_ctor_get(v_fst_573_, 0);
lean_inc(v_val_577_);
lean_dec_ref_known(v_fst_573_, 1);
v_tag_578_ = 0;
struct lean_results_1 _res = {v_val_577_, v_tag_578_};
return _res;
}
else
{
lean_object* v___x_574_; 
v___x_574_ = lean_obj_once(&l_Lean_Core_CoreM_parFirst___redArg___closed__1, &l_Lean_Core_CoreM_parFirst___redArg___closed__1_once, _init_l_Lean_Core_CoreM_parFirst___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg(v___x_574_, v_a_563_, v_a_564_);
}
}
else
{
uint8_t v_tag_579_; 
v_tag_579_ = 1;
struct lean_results_1 _res = {v___y_571_, v_tag_579_};
return _res;
}
}
else
{
uint8_t v_tag_580_; 
v_tag_580_ = 1;
struct lean_results_1 _res = {v___y_566_, v_tag_580_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parFirst___redArg___boxed(lean_object* v_jobs_581_, lean_object* v_cancel_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
uint8_t v_cancel_boxed_586_; lean_object* v_res_587_; 
v_cancel_boxed_586_ = lean_unbox(v_cancel_582_);
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parFirst___redArg(v_jobs_581_, v_cancel_boxed_586_, v_a_583_, v_a_584_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
return v_res_587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_CoreM_parFirst(lean_object* v_00_u03b1_588_, lean_object* v_jobs_589_, uint8_t v_cancel_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
return l_Lean_Core_CoreM_parFirst___redArg(v_jobs_589_, v_cancel_590_, v_a_591_, v_a_592_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_CoreM_parFirst___boxed(lean_object* v_00_u03b1_596_, lean_object* v_jobs_597_, lean_object* v_cancel_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_){
_start:
{
uint8_t v_cancel_boxed_602_; lean_object* v_res_603_; 
v_cancel_boxed_602_ = lean_unbox(v_cancel_598_);
{
struct lean_results_1 _res = l_Lean_Core_CoreM_parFirst(v_00_u03b1_596_, v_jobs_597_, v_cancel_boxed_602_, v_a_599_, v_a_600_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
lean_dec(v_a_600_);
lean_dec_ref(v_a_599_);
return v_res_603_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0(lean_object* v_00_u03b1_604_, uint8_t v_cancel_605_, lean_object* v_fst_606_, lean_object* v_inst_607_, lean_object* v_R_608_, lean_object* v_a_609_, lean_object* v_b_610_, lean_object* v_c_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg(v_cancel_605_, v_fst_606_, v_a_609_, v_b_610_, v___y_612_, v___y_613_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___boxed(lean_object* v_00_u03b1_617_, lean_object* v_cancel_618_, lean_object* v_fst_619_, lean_object* v_inst_620_, lean_object* v_R_621_, lean_object* v_a_622_, lean_object* v_b_623_, lean_object* v_c_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_){
_start:
{
uint8_t v_cancel_boxed_628_; lean_object* v_res_629_; 
v_cancel_boxed_628_ = lean_unbox(v_cancel_618_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0(v_00_u03b1_617_, v_cancel_boxed_628_, v_fst_619_, v_inst_620_, v_R_621_, v_a_622_, v_b_623_, v_c_624_, v___y_625_, v___y_626_);
v_res_629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_629_, 0, _res.v0);
}
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
return v_res_629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1(lean_object* v_00_u03b1_630_, lean_object* v_msg_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
return l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___redArg(v_msg_631_, v___y_632_, v___y_633_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1___boxed(lean_object* v_00_u03b1_637_, lean_object* v_msg_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1(v_00_u03b1_637_, v_msg_638_, v___y_639_, v___y_640_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
return v_res_642_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg(lean_object* v_x_643_, lean_object* v_x_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
if (!lean_is_scalar(v_x_643_))
{
lean_object* v_head_652_; lean_object* v_tail_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_665_; 
v_head_652_ = lean_ctor_get(v_x_643_, 0);
v_tail_653_ = lean_ctor_get(v_x_643_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v_x_643_);
if (v_isSharedCheck_665_ == 0)
{
v___x_655_ = v_x_643_;
v_isShared_656_ = v_isSharedCheck_665_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_tail_653_);
lean_inc(v_head_652_);
lean_dec(v_x_643_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_665_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___y_657_; uint8_t v___y_658_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask_x27___redArg(v_head_652_, v___y_645_, v___y_646_, v___y_647_, v___y_648_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
if (v___y_658_ == 0)
{
lean_object* v___x_660_; 
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 1, v_x_644_);
lean_ctor_set(v___x_655_, 0, v___y_657_);
v___x_660_ = v___x_655_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___y_657_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_x_644_);
v___x_660_ = v_reuseFailAlloc_663_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
v_x_643_ = v_tail_653_;
v_x_644_ = v___x_660_;
goto _start;
}
}
else
{
uint8_t v_tag_664_; 
lean_del_object(v___x_655_);
lean_dec(v_tail_653_);
lean_dec(v_x_644_);
v_tag_664_ = 1;
struct lean_results_1 _res = {v___y_657_, v_tag_664_};
return _res;
}
}
}
else
{
lean_object* v___x_650_; uint8_t v_tag_651_; 
v___x_650_ = l_List_reverse___redArg(v_x_644_);
v_tag_651_ = 0;
struct lean_results_1 _res = {v___x_650_, v_tag_651_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg___boxed(lean_object* v_x_666_, lean_object* v_x_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg(v_x_666_, v_x_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg(lean_object* v_as_x27_674_, lean_object* v_b_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
if (!lean_is_scalar(v_as_x27_674_))
{
lean_object* v_head_682_; lean_object* v_tail_683_; lean_object* v_a_685_; lean_object* v_a_690_; lean_object* v___x_1850__overap_696_; lean_object* v___x_697_; 
v_head_682_ = lean_ctor_get(v_as_x27_674_, 0);
v_tail_683_ = lean_ctor_get(v_as_x27_674_, 1);
lean_inc(v_head_682_);
v___x_1850__overap_696_ = lean_task_get_own(v_head_682_);
lean_inc(v___y_679_);
lean_inc_ref(v___y_678_);
lean_inc(v___y_677_);
lean_inc_ref(v___y_676_);
v___x_697_ = lean_apply_5(v___x_1850__overap_696_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, lean_box(0));
if (lean_ptr_tag(v___x_697_) == 0)
{
lean_object* v_a_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_708_; 
v_a_698_ = lean_ctor_get(v___x_697_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_697_);
if (v_isSharedCheck_708_ == 0)
{
v___x_700_ = v___x_697_;
v_isShared_701_ = v_isSharedCheck_708_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_a_698_);
lean_dec(v___x_697_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_708_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___y_702_; uint8_t v___y_703_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_677_, v___y_679_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
if (v___y_703_ == 0)
{
lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_704_, 0, v_a_698_);
lean_ctor_set(v___x_704_, 1, v___y_702_);
if (v_isShared_701_ == 0)
{
lean_ctor_set_tag(v___x_700_, 1);
lean_ctor_set(v___x_700_, 0, v___x_704_);
v___x_706_ = v___x_700_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_704_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
v_a_685_ = v___x_706_;
goto v___jp_684_;
}
}
else
{
lean_del_object(v___x_700_);
lean_dec(v_a_698_);
v_a_690_ = v___y_702_;
goto v___jp_689_;
}
}
}
else
{
lean_object* v_a_709_; 
v_a_709_ = lean_ctor_get(v___x_697_, 0);
lean_inc(v_a_709_);
lean_dec_ref_known(v___x_697_, 1);
v_a_690_ = v_a_709_;
goto v___jp_689_;
}
v___jp_684_:
{
lean_object* v___x_686_; 
v___x_686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_686_, 0, v_a_685_);
lean_ctor_set(v___x_686_, 1, v_b_675_);
v_as_x27_674_ = v_tail_683_;
v_b_675_ = v___x_686_;
goto _start;
}
v___jp_689_:
{
uint8_t v___x_691_; 
v___x_691_ = l_Lean_Exception_isInterrupt(v_a_690_);
if (v___x_691_ == 0)
{
uint8_t v___x_692_; 
lean_inc_ref(v_a_690_);
v___x_692_ = l_Lean_Exception_isRuntime(v_a_690_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; 
v___x_693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_693_, 0, v_a_690_);
v_a_685_ = v___x_693_;
goto v___jp_684_;
}
else
{
uint8_t v_tag_694_; 
lean_dec(v_b_675_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v_a_690_, v_tag_694_};
return _res;
}
}
else
{
uint8_t v_tag_695_; 
lean_dec(v_b_675_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v_a_690_, v_tag_695_};
return _res;
}
}
}
else
{
uint8_t v_tag_681_; 
v_tag_681_ = 0;
struct lean_results_1 _res = {v_b_675_, v_tag_681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg___boxed(lean_object* v_as_x27_710_, lean_object* v_b_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_){
_start:
{
lean_object* v_res_717_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg(v_as_x27_710_, v_b_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
v_res_717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_717_, 0, _res.v0);
}
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec(v_as_x27_710_);
return v_res_717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par___redArg(lean_object* v_jobs_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___y_726_; uint8_t v___y_727_; 
v___x_724_ = lean_st_ref_get(v_a_720_);
v___x_725_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg(v_jobs_718_, v___x_725_, v_a_719_, v_a_720_, v_a_721_, v_a_722_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
if (v___y_727_ == 0)
{
lean_object* v___y_728_; uint8_t v___y_729_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg(v___y_726_, v___x_725_, v_a_719_, v_a_720_, v_a_721_, v_a_722_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
lean_dec(v___y_726_);
if (v___y_729_ == 0)
{
lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v_tag_732_; 
v___x_730_ = lean_st_ref_swap(v_a_720_, v___x_724_);
lean_dec(v___x_730_);
v___x_731_ = l_List_reverse___redArg(v___y_728_);
v_tag_732_ = 0;
struct lean_results_1 _res = {v___x_731_, v_tag_732_};
return _res;
}
else
{
lean_dec(v___x_724_);
struct lean_results_1 _res = {v___y_728_, v___y_729_};
return _res;
}
}
else
{
uint8_t v_tag_733_; 
lean_dec(v___x_724_);
v_tag_733_ = 1;
struct lean_results_1 _res = {v___y_726_, v_tag_733_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par___redArg___boxed(lean_object* v_jobs_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_){
_start:
{
lean_object* v_res_740_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_par___redArg(v_jobs_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_);
v_res_740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_740_, 0, _res.v0);
}
lean_dec(v_a_738_);
lean_dec_ref(v_a_737_);
lean_dec(v_a_736_);
lean_dec_ref(v_a_735_);
return v_res_740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par(lean_object* v_00_u03b1_741_, lean_object* v_jobs_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_){
_start:
{
return l_Lean_Meta_MetaM_par___redArg(v_jobs_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par___boxed(lean_object* v_00_u03b1_750_, lean_object* v_jobs_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v_res_757_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_par(v_00_u03b1_750_, v_jobs_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
return v_res_757_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0(lean_object* v_00_u03b1_758_, lean_object* v_x_759_, lean_object* v_x_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
return l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg(v_x_759_, v_x_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___boxed(lean_object* v_00_u03b1_768_, lean_object* v_x_769_, lean_object* v_x_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
lean_object* v_res_776_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0(v_00_u03b1_768_, v_x_769_, v_x_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_);
v_res_776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_776_, 0, _res.v0);
}
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
return v_res_776_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1(lean_object* v_00_u03b1_777_, lean_object* v_as_778_, lean_object* v_as_x27_779_, lean_object* v_b_780_, lean_object* v_a_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg(v_as_x27_779_, v_b_780_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___boxed(lean_object* v_00_u03b1_789_, lean_object* v_as_790_, lean_object* v_as_x27_791_, lean_object* v_b_792_, lean_object* v_a_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
lean_object* v_res_799_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1(v_00_u03b1_789_, v_as_790_, v_as_x27_791_, v_b_792_, v_a_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v_as_x27_791_);
lean_dec(v_as_790_);
return v_res_799_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg(lean_object* v_as_x27_800_, lean_object* v_b_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
if (!lean_is_scalar(v_as_x27_800_))
{
lean_object* v_head_808_; lean_object* v_tail_809_; lean_object* v___x_1507__overap_810_; lean_object* v___x_811_; 
v_head_808_ = lean_ctor_get(v_as_x27_800_, 0);
v_tail_809_ = lean_ctor_get(v_as_x27_800_, 1);
lean_inc(v_head_808_);
v___x_1507__overap_810_ = lean_task_get_own(v_head_808_);
lean_inc(v___y_805_);
lean_inc_ref(v___y_804_);
lean_inc(v___y_803_);
lean_inc_ref(v___y_802_);
v___x_811_ = lean_apply_5(v___x_1507__overap_810_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, lean_box(0));
if (lean_ptr_tag(v___x_811_) == 0)
{
lean_object* v_a_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_822_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_822_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_822_ == 0)
{
v___x_814_ = v___x_811_;
v_isShared_815_ = v_isSharedCheck_822_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_a_812_);
lean_dec(v___x_811_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_822_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v___x_817_; 
if (v_isShared_815_ == 0)
{
lean_ctor_set_tag(v___x_814_, 1);
v___x_817_ = v___x_814_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_a_812_);
v___x_817_ = v_reuseFailAlloc_821_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
lean_object* v___x_818_; 
v___x_818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
lean_ctor_set(v___x_818_, 1, v_b_801_);
v_as_x27_800_ = v_tail_809_;
v_b_801_ = v___x_818_;
goto _start;
}
}
}
else
{
lean_object* v_a_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_837_; 
v_a_823_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_837_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_837_ == 0)
{
v___x_825_ = v___x_811_;
v_isShared_826_ = v_isSharedCheck_837_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_a_823_);
lean_dec(v___x_811_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_837_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
uint8_t v___x_827_; 
v___x_827_ = l_Lean_Exception_isInterrupt(v_a_823_);
if (v___x_827_ == 0)
{
uint8_t v___x_828_; 
lean_inc(v_a_823_);
v___x_828_ = l_Lean_Exception_isRuntime(v_a_823_);
if (v___x_828_ == 0)
{
lean_object* v___x_830_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set_tag(v___x_825_, 0);
v___x_830_ = v___x_825_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_a_823_);
v___x_830_ = v_reuseFailAlloc_834_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v___x_831_; 
v___x_831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
lean_ctor_set(v___x_831_, 1, v_b_801_);
v_as_x27_800_ = v_tail_809_;
v_b_801_ = v___x_831_;
goto _start;
}
}
else
{
uint8_t v_tag_835_; 
lean_del_object(v___x_825_);
lean_dec(v_b_801_);
v_tag_835_ = 1;
struct lean_results_1 _res = {v_a_823_, v_tag_835_};
return _res;
}
}
else
{
uint8_t v_tag_836_; 
lean_del_object(v___x_825_);
lean_dec(v_b_801_);
v_tag_836_ = 1;
struct lean_results_1 _res = {v_a_823_, v_tag_836_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_807_; 
v_tag_807_ = 0;
struct lean_results_1 _res = {v_b_801_, v_tag_807_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg___boxed(lean_object* v_as_x27_838_, lean_object* v_b_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_){
_start:
{
lean_object* v_res_845_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg(v_as_x27_838_, v_b_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
lean_dec(v___y_841_);
lean_dec_ref(v___y_840_);
lean_dec(v_as_x27_838_);
return v_res_845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par_x27___redArg(lean_object* v_jobs_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___y_854_; uint8_t v___y_855_; 
v___x_852_ = lean_st_ref_get(v_a_848_);
v___x_853_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg(v_jobs_846_, v___x_853_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
lean_object* v___y_856_; uint8_t v___y_857_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg(v___y_854_, v___x_853_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
v___y_856_ = _res.v0;
v___y_857_ = _res.v1;
}
lean_dec(v___y_854_);
if (v___y_857_ == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; uint8_t v_tag_860_; 
v___x_858_ = lean_st_ref_swap(v_a_848_, v___x_852_);
lean_dec(v___x_858_);
v___x_859_ = l_List_reverse___redArg(v___y_856_);
v_tag_860_ = 0;
struct lean_results_1 _res = {v___x_859_, v_tag_860_};
return _res;
}
else
{
lean_dec(v___x_852_);
struct lean_results_1 _res = {v___y_856_, v___y_857_};
return _res;
}
}
else
{
uint8_t v_tag_861_; 
lean_dec(v___x_852_);
v_tag_861_ = 1;
struct lean_results_1 _res = {v___y_854_, v_tag_861_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par_x27___redArg___boxed(lean_object* v_jobs_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_){
_start:
{
lean_object* v_res_868_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_par_x27___redArg(v_jobs_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_);
v_res_868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_868_, 0, _res.v0);
}
lean_dec(v_a_866_);
lean_dec_ref(v_a_865_);
lean_dec(v_a_864_);
lean_dec_ref(v_a_863_);
return v_res_868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_par_x27(lean_object* v_00_u03b1_869_, lean_object* v_jobs_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
return l_Lean_Meta_MetaM_par_x27___redArg(v_jobs_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_par_x27___boxed(lean_object* v_00_u03b1_878_, lean_object* v_jobs_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v_res_885_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_par_x27(v_00_u03b1_878_, v_jobs_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_);
v_res_885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_885_, 0, _res.v0);
}
lean_dec(v_a_883_);
lean_dec_ref(v_a_882_);
lean_dec(v_a_881_);
lean_dec_ref(v_a_880_);
return v_res_885_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0(lean_object* v_00_u03b1_886_, lean_object* v_as_887_, lean_object* v_as_x27_888_, lean_object* v_b_889_, lean_object* v_a_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg(v_as_x27_888_, v_b_889_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___boxed(lean_object* v_00_u03b1_898_, lean_object* v_as_899_, lean_object* v_as_x27_900_, lean_object* v_b_901_, lean_object* v_a_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0(v_00_u03b1_898_, v_as_899_, v_as_x27_900_, v_b_901_, v_a_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v_as_x27_900_);
lean_dec(v_as_899_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg(lean_object* v_x_909_, lean_object* v_x_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
if (!lean_is_scalar(v_x_909_))
{
lean_object* v_head_918_; lean_object* v_tail_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_931_; 
v_head_918_ = lean_ctor_get(v_x_909_, 0);
v_tail_919_ = lean_ctor_get(v_x_909_, 1);
v_isSharedCheck_931_ = !lean_is_exclusive(v_x_909_);
if (v_isSharedCheck_931_ == 0)
{
v___x_921_ = v_x_909_;
v_isShared_922_ = v_isSharedCheck_931_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_tail_919_);
lean_inc(v_head_918_);
lean_dec(v_x_909_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_931_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___y_923_; uint8_t v___y_924_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_asTask___redArg(v_head_918_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
lean_object* v___x_926_; 
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 1, v_x_910_);
lean_ctor_set(v___x_921_, 0, v___y_923_);
v___x_926_ = v___x_921_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v___y_923_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_x_910_);
v___x_926_ = v_reuseFailAlloc_929_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
v_x_909_ = v_tail_919_;
v_x_910_ = v___x_926_;
goto _start;
}
}
else
{
uint8_t v_tag_930_; 
lean_del_object(v___x_921_);
lean_dec(v_tail_919_);
lean_dec(v_x_910_);
v_tag_930_ = 1;
struct lean_results_1 _res = {v___y_923_, v_tag_930_};
return _res;
}
}
}
else
{
lean_object* v___x_916_; uint8_t v_tag_917_; 
v___x_916_ = l_List_reverse___redArg(v_x_910_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg___boxed(lean_object* v_x_932_, lean_object* v_x_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_){
_start:
{
lean_object* v_res_939_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg(v_x_932_, v_x_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterWithCancel___redArg(lean_object* v_jobs_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_){
_start:
{
lean_object* v___x_946_; lean_object* v___y_947_; uint8_t v___y_948_; 
v___x_946_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg(v_jobs_940_, v___x_946_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v___x_949_; lean_object* v_fst_950_; lean_object* v_snd_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_960_; 
v___x_949_ = l_List_unzipTR___redArg(v___y_947_);
v_fst_950_ = lean_ctor_get(v___x_949_, 0);
v_snd_951_ = lean_ctor_get(v___x_949_, 1);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_949_);
if (v_isSharedCheck_960_ == 0)
{
v___x_953_ = v___x_949_;
v_isShared_954_ = v_isSharedCheck_960_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_snd_951_);
lean_inc(v_fst_950_);
lean_dec(v___x_949_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_960_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_955_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_955_, 0, v_fst_950_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v___x_955_);
v___x_957_ = v___x_953_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_955_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v_snd_951_);
v___x_957_ = v_reuseFailAlloc_959_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
uint8_t v_tag_958_; 
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
}
}
else
{
uint8_t v_tag_961_; 
v_tag_961_ = 1;
struct lean_results_1 _res = {v___y_947_, v_tag_961_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterWithCancel___redArg___boxed(lean_object* v_jobs_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterWithCancel___redArg(v_jobs_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
return v_res_968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterWithCancel(lean_object* v_00_u03b1_969_, lean_object* v_jobs_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_){
_start:
{
return l_Lean_Meta_MetaM_parIterWithCancel___redArg(v_jobs_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterWithCancel___boxed(lean_object* v_00_u03b1_978_, lean_object* v_jobs_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterWithCancel(v_00_u03b1_978_, v_jobs_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0(lean_object* v_00_u03b1_986_, lean_object* v_x_987_, lean_object* v_x_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
return l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg(v_x_987_, v_x_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___boxed(lean_object* v_00_u03b1_996_, lean_object* v_x_997_, lean_object* v_x_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v_res_1004_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0(v_00_u03b1_996_, v_x_997_, v_x_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_);
v_res_1004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1004_, 0, _res.v0);
}
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
return v_res_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIter___redArg(lean_object* v_jobs_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_){
_start:
{
lean_object* v___y_1011_; uint8_t v___y_1012_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterWithCancel___redArg(v_jobs_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1012_ == 0)
{
lean_object* v_snd_1013_; uint8_t v_tag_1014_; 
v_snd_1013_ = lean_ctor_get(v___y_1011_, 1);
lean_inc(v_snd_1013_);
lean_dec(v___y_1011_);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v_snd_1013_, v_tag_1014_};
return _res;
}
else
{
uint8_t v_tag_1015_; 
v_tag_1015_ = 1;
struct lean_results_1 _res = {v___y_1011_, v_tag_1015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIter___redArg___boxed(lean_object* v_jobs_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIter___redArg(v_jobs_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v_a_1020_);
lean_dec_ref(v_a_1019_);
lean_dec(v_a_1018_);
lean_dec_ref(v_a_1017_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIter(lean_object* v_00_u03b1_1023_, lean_object* v_jobs_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
return l_Lean_Meta_MetaM_parIter___redArg(v_jobs_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIter___boxed(lean_object* v_00_u03b1_1032_, lean_object* v_jobs_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIter(v_00_u03b1_1032_, v_jobs_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v_a_1037_);
lean_dec_ref(v_a_1036_);
lean_dec(v_a_1035_);
lean_dec_ref(v_a_1034_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg(lean_object* v_jobs_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v___x_1046_; lean_object* v___y_1047_; uint8_t v___y_1048_; 
v___x_1046_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg(v_jobs_1040_, v___x_1046_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
lean_object* v___x_1049_; lean_object* v_fst_1050_; lean_object* v_snd_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1060_; 
v___x_1049_ = l_List_unzipTR___redArg(v___y_1047_);
v_fst_1050_ = lean_ctor_get(v___x_1049_, 0);
v_snd_1051_ = lean_ctor_get(v___x_1049_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1053_ = v___x_1049_;
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_snd_1051_);
lean_inc(v_fst_1050_);
lean_dec(v___x_1049_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1055_; lean_object* v___x_1057_; 
v___x_1055_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_1055_, 0, v_fst_1050_);
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 0, v___x_1055_);
v___x_1057_ = v___x_1053_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_snd_1051_);
v___x_1057_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
uint8_t v_tag_1058_; 
v_tag_1058_ = 0;
struct lean_results_1 _res = {v___x_1057_, v_tag_1058_};
return _res;
}
}
}
else
{
uint8_t v_tag_1061_; 
v_tag_1061_ = 1;
struct lean_results_1 _res = {v___y_1047_, v_tag_1061_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg___boxed(lean_object* v_jobs_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg(v_jobs_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v_a_1066_);
lean_dec_ref(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedyWithCancel(lean_object* v_00_u03b1_1069_, lean_object* v_jobs_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
return l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg(v_jobs_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedyWithCancel___boxed(lean_object* v_00_u03b1_1078_, lean_object* v_jobs_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v_res_1085_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterGreedyWithCancel(v_00_u03b1_1078_, v_jobs_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
v_res_1085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1085_, 0, _res.v0);
}
lean_dec(v_a_1083_);
lean_dec_ref(v_a_1082_);
lean_dec(v_a_1081_);
lean_dec_ref(v_a_1080_);
return v_res_1085_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedy___redArg(lean_object* v_jobs_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_){
_start:
{
lean_object* v___y_1092_; uint8_t v___y_1093_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg(v_jobs_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_);
v___y_1092_ = _res.v0;
v___y_1093_ = _res.v1;
}
if (v___y_1093_ == 0)
{
lean_object* v_snd_1094_; uint8_t v_tag_1095_; 
v_snd_1094_ = lean_ctor_get(v___y_1092_, 1);
lean_inc(v_snd_1094_);
lean_dec(v___y_1092_);
v_tag_1095_ = 0;
struct lean_results_1 _res = {v_snd_1094_, v_tag_1095_};
return _res;
}
else
{
uint8_t v_tag_1096_; 
v_tag_1096_ = 1;
struct lean_results_1 _res = {v___y_1092_, v_tag_1096_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedy___redArg___boxed(lean_object* v_jobs_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v_res_1103_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterGreedy___redArg(v_jobs_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_);
v_res_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1103_, 0, _res.v0);
}
lean_dec(v_a_1101_);
lean_dec_ref(v_a_1100_);
lean_dec(v_a_1099_);
lean_dec_ref(v_a_1098_);
return v_res_1103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parIterGreedy(lean_object* v_00_u03b1_1104_, lean_object* v_jobs_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_){
_start:
{
return l_Lean_Meta_MetaM_parIterGreedy___redArg(v_jobs_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parIterGreedy___boxed(lean_object* v_00_u03b1_1113_, lean_object* v_jobs_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterGreedy(v_00_u03b1_1113_, v_jobs_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0(lean_object* v_a_1121_, lean_object* v___x_1122_, lean_object* v_____r_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v_tag_1132_; 
v___x_1129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1129_, 0, v_a_1121_);
v___x_1130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
lean_ctor_set(v___x_1130_, 1, v___x_1122_);
v___x_1131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
v_tag_1132_ = 0;
struct lean_results_1 _res = {v___x_1131_, v_tag_1132_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0___boxed(lean_object* v_a_1133_, lean_object* v___x_1134_, lean_object* v_____r_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_res_1141_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0(v_a_1133_, v___x_1134_, v_____r_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v_res_1141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1141_, 0, _res.v0);
}
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
return v_res_1141_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg(uint8_t v_cancel_1142_, lean_object* v_fst_1143_, lean_object* v_a_1144_, lean_object* v_b_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
if (!lean_is_scalar(v_a_1144_))
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v_fst_1155_; lean_object* v_snd_1156_; lean_object* v___y_1158_; lean_object* v___x_1167_; 
lean_dec_ref(v_b_1145_);
v___x_1152_ = lean_box(0);
v___x_1153_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
v___x_1154_ = l_IO_waitAny_x27___redArg(v_a_1144_);
v_fst_1155_ = lean_ctor_get(v___x_1154_, 0);
lean_inc(v_fst_1155_);
v_snd_1156_ = lean_ctor_get(v___x_1154_, 1);
lean_inc(v_snd_1156_);
lean_dec_ref(v___x_1154_);
lean_inc(v___y_1149_);
lean_inc_ref(v___y_1148_);
lean_inc(v___y_1147_);
lean_inc_ref(v___y_1146_);
v___x_1167_ = lean_apply_5(v_fst_1155_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, lean_box(0));
if (lean_ptr_tag(v___x_1167_) == 0)
{
if (v_cancel_1142_ == 0)
{
lean_object* v_a_1168_; lean_object* v___x_1169_; 
v_a_1168_ = lean_ctor_get(v___x_1167_, 0);
lean_inc(v_a_1168_);
lean_dec_ref_known(v___x_1167_, 1);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0(v_a_1168_, v___x_1152_, v___x_1152_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v___x_1169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1169_, 0, _res.v0);
}
v___y_1158_ = v___x_1169_;
goto v___jp_1157_;
}
else
{
lean_object* v_a_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v_a_1170_ = lean_ctor_get(v___x_1167_, 0);
lean_inc(v_a_1170_);
lean_dec_ref_known(v___x_1167_, 1);
lean_inc_ref(v_fst_1143_);
v___x_1171_ = lean_apply_1(v_fst_1143_, lean_box(0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___lam__0(v_a_1170_, v___x_1152_, v___x_1171_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v___x_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1172_, 0, _res.v0);
}
v___y_1158_ = v___x_1172_;
goto v___jp_1157_;
}
}
else
{
lean_object* v_a_1173_; uint8_t v___x_1174_; 
v_a_1173_ = lean_ctor_get(v___x_1167_, 0);
lean_inc(v_a_1173_);
lean_dec_ref_known(v___x_1167_, 1);
v___x_1174_ = l_Lean_Exception_isInterrupt(v_a_1173_);
if (v___x_1174_ == 0)
{
uint8_t v___x_1175_; 
lean_inc(v_a_1173_);
v___x_1175_ = l_Lean_Exception_isRuntime(v_a_1173_);
if (v___x_1175_ == 0)
{
lean_dec(v_a_1173_);
v_a_1144_ = v_snd_1156_;
v_b_1145_ = v___x_1153_;
goto _start;
}
else
{
uint8_t v_tag_1178_; 
lean_dec(v_snd_1156_);
lean_dec_ref(v_fst_1143_);
v_tag_1178_ = 1;
struct lean_results_1 _res = {v_a_1173_, v_tag_1178_};
return _res;
}
}
else
{
uint8_t v_tag_1179_; 
lean_dec(v_snd_1156_);
lean_dec_ref(v_fst_1143_);
v_tag_1179_ = 1;
struct lean_results_1 _res = {v_a_1173_, v_tag_1179_};
return _res;
}
}
v___jp_1157_:
{
if (lean_ptr_tag(v___y_1158_) == 0)
{
lean_object* v_a_1159_; 
v_a_1159_ = lean_ctor_get(v___y_1158_, 0);
lean_inc(v_a_1159_);
lean_dec_ref_known(v___y_1158_, 1);
if (lean_obj_tag(v_a_1159_) == 0)
{
lean_object* v_a_1160_; uint8_t v_tag_1161_; 
lean_dec(v_snd_1156_);
lean_dec_ref(v_fst_1143_);
v_a_1160_ = lean_ctor_get(v_a_1159_, 0);
lean_inc(v_a_1160_);
lean_dec_ref_known(v_a_1159_, 1);
v_tag_1161_ = 0;
struct lean_results_1 _res = {v_a_1160_, v_tag_1161_};
return _res;
}
else
{
lean_object* v_a_1162_; 
v_a_1162_ = lean_ctor_get(v_a_1159_, 0);
lean_inc(v_a_1162_);
lean_dec_ref_known(v_a_1159_, 1);
v_a_1144_ = v_snd_1156_;
v_b_1145_ = v_a_1162_;
goto _start;
}
}
else
{
lean_object* v_a_1165_; uint8_t v_tag_1166_; 
lean_dec(v_snd_1156_);
lean_dec_ref(v_fst_1143_);
v_a_1165_ = lean_ctor_get(v___y_1158_, 0);
lean_inc(v_a_1165_);
lean_dec_ref_known(v___y_1158_, 1);
v_tag_1166_ = 1;
struct lean_results_1 _res = {v_a_1165_, v_tag_1166_};
return _res;
}
}
}
else
{
uint8_t v_tag_1151_; 
lean_dec_ref(v_fst_1143_);
v_tag_1151_ = 0;
struct lean_results_1 _res = {v_b_1145_, v_tag_1151_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg___boxed(lean_object* v_cancel_1180_, lean_object* v_fst_1181_, lean_object* v_a_1182_, lean_object* v_b_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
uint8_t v_cancel_boxed_1189_; lean_object* v_res_1190_; 
v_cancel_boxed_1189_ = lean_unbox(v_cancel_1180_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg(v_cancel_boxed_1189_, v_fst_1181_, v_a_1182_, v_b_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
return v_res_1190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1(lean_object* v_msgData_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v___x_1197_; lean_object* v_env_1198_; uint8_t v___x_1199_; lean_object* v_env_1200_; lean_object* v___x_1201_; lean_object* v_toCold_1202_; lean_object* v_mctx_1203_; lean_object* v_lctx_1204_; lean_object* v_options_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; uint8_t v_tag_1208_; 
v___x_1197_ = lean_st_ref_get(v___y_1195_);
v_env_1198_ = lean_ctor_get(v___x_1197_, 0);
lean_inc_ref(v_env_1198_);
lean_dec(v___x_1197_);
v___x_1199_ = 0;
v_env_1200_ = l_Lean_Environment_setRecordingDeps(v_env_1198_, v___x_1199_);
v___x_1201_ = lean_st_ref_get(v___y_1193_);
v_toCold_1202_ = lean_ctor_get(v___y_1194_, 0);
v_mctx_1203_ = lean_ctor_get(v___x_1201_, 0);
lean_inc_ref(v_mctx_1203_);
lean_dec(v___x_1201_);
v_lctx_1204_ = lean_ctor_get(v___y_1192_, 2);
v_options_1205_ = lean_ctor_get(v_toCold_1202_, 2);
lean_inc_ref(v_options_1205_);
lean_inc_ref(v_lctx_1204_);
v___x_1206_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1206_, 0, v_env_1200_);
lean_ctor_set(v___x_1206_, 1, v_mctx_1203_);
lean_ctor_set(v___x_1206_, 2, v_lctx_1204_);
lean_ctor_set(v___x_1206_, 3, v_options_1205_);
v___x_1207_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
lean_ctor_set(v___x_1207_, 1, v_msgData_1191_);
v_tag_1208_ = 0;
struct lean_results_1 _res = {v___x_1207_, v_tag_1208_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1___boxed(lean_object* v_msgData_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v_res_1215_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1(v_msgData_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v_res_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1215_, 0, _res.v0);
}
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg(lean_object* v_msg_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_ref_1222_; lean_object* v___y_1223_; uint8_t v___y_1224_; lean_object* v___x_1225_; uint8_t v_tag_1226_; 
v_ref_1222_ = lean_ctor_get(v___y_1219_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1(v_msg_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
lean_inc(v_ref_1222_);
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v_ref_1222_);
lean_ctor_set(v___x_1225_, 1, v___y_1223_);
v_tag_1226_ = 1;
struct lean_results_1 _res = {v___x_1225_, v_tag_1226_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg___boxed(lean_object* v_msg_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v_res_1233_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg(v_msg_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v_res_1233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1233_, 0, _res.v0);
}
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
return v_res_1233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parFirst___redArg(lean_object* v_jobs_1234_, uint8_t v_cancel_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_){
_start:
{
lean_object* v___y_1241_; uint8_t v___y_1242_; 
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg(v_jobs_1234_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
lean_object* v_fst_1243_; lean_object* v_snd_1244_; lean_object* v___x_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; 
v_fst_1243_ = lean_ctor_get(v___y_1241_, 0);
lean_inc(v_fst_1243_);
v_snd_1244_ = lean_ctor_get(v___y_1241_, 1);
lean_inc(v_snd_1244_);
lean_dec(v___y_1241_);
v___x_1245_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg(v_cancel_1235_, v_fst_1243_, v_snd_1244_, v___x_1245_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
if (v___y_1247_ == 0)
{
lean_object* v_fst_1248_; 
v_fst_1248_ = lean_ctor_get(v___y_1246_, 0);
lean_inc(v_fst_1248_);
lean_dec(v___y_1246_);
if (!lean_is_scalar(v_fst_1248_))
{
lean_object* v_val_1252_; uint8_t v_tag_1253_; 
v_val_1252_ = lean_ctor_get(v_fst_1248_, 0);
lean_inc(v_val_1252_);
lean_dec_ref_known(v_fst_1248_, 1);
v_tag_1253_ = 0;
struct lean_results_1 _res = {v_val_1252_, v_tag_1253_};
return _res;
}
else
{
lean_object* v___x_1249_; 
v___x_1249_ = lean_obj_once(&l_Lean_Core_CoreM_parFirst___redArg___closed__1, &l_Lean_Core_CoreM_parFirst___redArg___closed__1_once, _init_l_Lean_Core_CoreM_parFirst___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg(v___x_1249_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_);
}
}
else
{
uint8_t v_tag_1254_; 
v_tag_1254_ = 1;
struct lean_results_1 _res = {v___y_1246_, v_tag_1254_};
return _res;
}
}
else
{
uint8_t v_tag_1255_; 
v_tag_1255_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1255_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parFirst___redArg___boxed(lean_object* v_jobs_1256_, lean_object* v_cancel_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_){
_start:
{
uint8_t v_cancel_boxed_1263_; lean_object* v_res_1264_; 
v_cancel_boxed_1263_ = lean_unbox(v_cancel_1257_);
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parFirst___redArg(v_jobs_1256_, v_cancel_boxed_1263_, v_a_1258_, v_a_1259_, v_a_1260_, v_a_1261_);
v_res_1264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1264_, 0, _res.v0);
}
lean_dec(v_a_1261_);
lean_dec_ref(v_a_1260_);
lean_dec(v_a_1259_);
lean_dec_ref(v_a_1258_);
return v_res_1264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MetaM_parFirst(lean_object* v_00_u03b1_1265_, lean_object* v_jobs_1266_, uint8_t v_cancel_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_){
_start:
{
return l_Lean_Meta_MetaM_parFirst___redArg(v_jobs_1266_, v_cancel_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MetaM_parFirst___boxed(lean_object* v_00_u03b1_1275_, lean_object* v_jobs_1276_, lean_object* v_cancel_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
uint8_t v_cancel_boxed_1283_; lean_object* v_res_1284_; 
v_cancel_boxed_1283_ = lean_unbox(v_cancel_1277_);
{
struct lean_results_1 _res = l_Lean_Meta_MetaM_parFirst(v_00_u03b1_1275_, v_jobs_1276_, v_cancel_boxed_1283_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_);
v_res_1284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1284_, 0, _res.v0);
}
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
lean_dec(v_a_1279_);
lean_dec_ref(v_a_1278_);
return v_res_1284_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0(lean_object* v_00_u03b1_1285_, uint8_t v_cancel_1286_, lean_object* v_fst_1287_, lean_object* v_inst_1288_, lean_object* v_R_1289_, lean_object* v_a_1290_, lean_object* v_b_1291_, lean_object* v_c_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg(v_cancel_1286_, v_fst_1287_, v_a_1290_, v_b_1291_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___boxed(lean_object* v_00_u03b1_1300_, lean_object* v_cancel_1301_, lean_object* v_fst_1302_, lean_object* v_inst_1303_, lean_object* v_R_1304_, lean_object* v_a_1305_, lean_object* v_b_1306_, lean_object* v_c_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
uint8_t v_cancel_boxed_1313_; lean_object* v_res_1314_; 
v_cancel_boxed_1313_ = lean_unbox(v_cancel_1301_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0(v_00_u03b1_1300_, v_cancel_boxed_1313_, v_fst_1302_, v_inst_1303_, v_R_1304_, v_a_1305_, v_b_1306_, v_c_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
v_res_1314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1314_, 0, _res.v0);
}
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
return v_res_1314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1(lean_object* v_00_u03b1_1315_, lean_object* v_msg_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___redArg(v_msg_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1___boxed(lean_object* v_00_u03b1_1324_, lean_object* v_msg_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1(v_00_u03b1_1324_, v_msg_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
return v_res_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg(lean_object* v_x_1332_, lean_object* v_x_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
if (!lean_is_scalar(v_x_1332_))
{
lean_object* v_head_1343_; lean_object* v_tail_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1356_; 
v_head_1343_ = lean_ctor_get(v_x_1332_, 0);
v_tail_1344_ = lean_ctor_get(v_x_1332_, 1);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_x_1332_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1346_ = v_x_1332_;
v_isShared_1347_ = v_isSharedCheck_1356_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_tail_1344_);
lean_inc(v_head_1343_);
lean_dec(v_x_1332_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1356_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___y_1348_; uint8_t v___y_1349_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask___redArg(v_head_1343_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
lean_object* v___x_1351_; 
if (v_isShared_1347_ == 0)
{
lean_ctor_set(v___x_1346_, 1, v_x_1333_);
lean_ctor_set(v___x_1346_, 0, v___y_1348_);
v___x_1351_ = v___x_1346_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___y_1348_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_x_1333_);
v___x_1351_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
v_x_1332_ = v_tail_1344_;
v_x_1333_ = v___x_1351_;
goto _start;
}
}
else
{
uint8_t v_tag_1355_; 
lean_del_object(v___x_1346_);
lean_dec(v_tail_1344_);
lean_dec(v_x_1333_);
v_tag_1355_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1355_};
return _res;
}
}
}
else
{
lean_object* v___x_1341_; uint8_t v_tag_1342_; 
v___x_1341_ = l_List_reverse___redArg(v_x_1333_);
v_tag_1342_ = 0;
struct lean_results_1 _res = {v___x_1341_, v_tag_1342_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg___boxed(lean_object* v_x_1357_, lean_object* v_x_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg(v_x_1357_, v_x_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
return v_res_1366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg(lean_object* v_jobs_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_){
_start:
{
lean_object* v___x_1375_; lean_object* v___y_1376_; uint8_t v___y_1377_; 
v___x_1375_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg(v_jobs_1367_, v___x_1375_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_);
v___y_1376_ = _res.v0;
v___y_1377_ = _res.v1;
}
if (v___y_1377_ == 0)
{
lean_object* v___x_1378_; lean_object* v_fst_1379_; lean_object* v_snd_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1389_; 
v___x_1378_ = l_List_unzipTR___redArg(v___y_1376_);
v_fst_1379_ = lean_ctor_get(v___x_1378_, 0);
v_snd_1380_ = lean_ctor_get(v___x_1378_, 1);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1378_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1382_ = v___x_1378_;
v_isShared_1383_ = v_isSharedCheck_1389_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_snd_1380_);
lean_inc(v_fst_1379_);
lean_dec(v___x_1378_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1389_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1384_; lean_object* v___x_1386_; 
v___x_1384_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_1384_, 0, v_fst_1379_);
if (v_isShared_1383_ == 0)
{
lean_ctor_set(v___x_1382_, 0, v___x_1384_);
v___x_1386_ = v___x_1382_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1384_);
lean_ctor_set(v_reuseFailAlloc_1388_, 1, v_snd_1380_);
v___x_1386_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
uint8_t v_tag_1387_; 
v_tag_1387_ = 0;
struct lean_results_1 _res = {v___x_1386_, v_tag_1387_};
return _res;
}
}
}
else
{
uint8_t v_tag_1390_; 
v_tag_1390_ = 1;
struct lean_results_1 _res = {v___y_1376_, v_tag_1390_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg___boxed(lean_object* v_jobs_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_){
_start:
{
lean_object* v_res_1399_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg(v_jobs_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_);
v_res_1399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1399_, 0, _res.v0);
}
lean_dec(v_a_1397_);
lean_dec_ref(v_a_1396_);
lean_dec(v_a_1395_);
lean_dec_ref(v_a_1394_);
lean_dec(v_a_1393_);
lean_dec_ref(v_a_1392_);
return v_res_1399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterWithCancel(lean_object* v_00_u03b1_1400_, lean_object* v_jobs_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_){
_start:
{
return l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg(v_jobs_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterWithCancel___boxed(lean_object* v_00_u03b1_1411_, lean_object* v_jobs_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v_res_1420_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterWithCancel(v_00_u03b1_1411_, v_jobs_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_);
v_res_1420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1420_, 0, _res.v0);
}
lean_dec(v_a_1418_);
lean_dec_ref(v_a_1417_);
lean_dec(v_a_1416_);
lean_dec_ref(v_a_1415_);
lean_dec(v_a_1414_);
lean_dec_ref(v_a_1413_);
return v_res_1420_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0(lean_object* v_00_u03b1_1421_, lean_object* v_x_1422_, lean_object* v_x_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
return l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg(v_x_1422_, v_x_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___boxed(lean_object* v_00_u03b1_1433_, lean_object* v_x_1434_, lean_object* v_x_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
lean_object* v_res_1443_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0(v_00_u03b1_1433_, v_x_1434_, v_x_1435_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_);
v_res_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1443_, 0, _res.v0);
}
lean_dec(v___y_1441_);
lean_dec_ref(v___y_1440_);
lean_dec(v___y_1439_);
lean_dec_ref(v___y_1438_);
lean_dec(v___y_1437_);
lean_dec_ref(v___y_1436_);
return v_res_1443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIter___redArg(lean_object* v_jobs_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v___y_1452_; uint8_t v___y_1453_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg(v_jobs_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
lean_object* v_snd_1454_; uint8_t v_tag_1455_; 
v_snd_1454_ = lean_ctor_get(v___y_1452_, 1);
lean_inc(v_snd_1454_);
lean_dec(v___y_1452_);
v_tag_1455_ = 0;
struct lean_results_1 _res = {v_snd_1454_, v_tag_1455_};
return _res;
}
else
{
uint8_t v_tag_1456_; 
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIter___redArg___boxed(lean_object* v_jobs_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_){
_start:
{
lean_object* v_res_1465_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIter___redArg(v_jobs_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_);
v_res_1465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1465_, 0, _res.v0);
}
lean_dec(v_a_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_a_1461_);
lean_dec_ref(v_a_1460_);
lean_dec(v_a_1459_);
lean_dec_ref(v_a_1458_);
return v_res_1465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIter(lean_object* v_00_u03b1_1466_, lean_object* v_jobs_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_){
_start:
{
return l_Lean_Elab_Term_TermElabM_parIter___redArg(v_jobs_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIter___boxed(lean_object* v_00_u03b1_1477_, lean_object* v_jobs_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIter(v_00_u03b1_1477_, v_jobs_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec(v_a_1484_);
lean_dec_ref(v_a_1483_);
lean_dec(v_a_1482_);
lean_dec_ref(v_a_1481_);
lean_dec(v_a_1480_);
lean_dec_ref(v_a_1479_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg(lean_object* v_jobs_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v___x_1495_; lean_object* v___y_1496_; uint8_t v___y_1497_; 
v___x_1495_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg(v_jobs_1487_, v___x_1495_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
if (v___y_1497_ == 0)
{
lean_object* v___x_1498_; lean_object* v_fst_1499_; lean_object* v_snd_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1509_; 
v___x_1498_ = l_List_unzipTR___redArg(v___y_1496_);
v_fst_1499_ = lean_ctor_get(v___x_1498_, 0);
v_snd_1500_ = lean_ctor_get(v___x_1498_, 1);
v_isSharedCheck_1509_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1509_ == 0)
{
v___x_1502_ = v___x_1498_;
v_isShared_1503_ = v_isSharedCheck_1509_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_snd_1500_);
lean_inc(v_fst_1499_);
lean_dec(v___x_1498_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1509_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1504_; lean_object* v___x_1506_; 
v___x_1504_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_1504_, 0, v_fst_1499_);
if (v_isShared_1503_ == 0)
{
lean_ctor_set(v___x_1502_, 0, v___x_1504_);
v___x_1506_ = v___x_1502_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1504_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_snd_1500_);
v___x_1506_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
uint8_t v_tag_1507_; 
v_tag_1507_ = 0;
struct lean_results_1 _res = {v___x_1506_, v_tag_1507_};
return _res;
}
}
}
else
{
uint8_t v_tag_1510_; 
v_tag_1510_ = 1;
struct lean_results_1 _res = {v___y_1496_, v_tag_1510_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg___boxed(lean_object* v_jobs_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_){
_start:
{
lean_object* v_res_1519_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg(v_jobs_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_);
v_res_1519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1519_, 0, _res.v0);
}
lean_dec(v_a_1517_);
lean_dec_ref(v_a_1516_);
lean_dec(v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec_ref(v_a_1512_);
return v_res_1519_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel(lean_object* v_00_u03b1_1520_, lean_object* v_jobs_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_){
_start:
{
return l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg(v_jobs_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___boxed(lean_object* v_00_u03b1_1531_, lean_object* v_jobs_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_){
_start:
{
lean_object* v_res_1540_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel(v_00_u03b1_1531_, v_jobs_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_, v_a_1538_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
lean_dec(v_a_1538_);
lean_dec_ref(v_a_1537_);
lean_dec(v_a_1536_);
lean_dec_ref(v_a_1535_);
lean_dec(v_a_1534_);
lean_dec_ref(v_a_1533_);
return v_res_1540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedy___redArg(lean_object* v_jobs_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v___y_1549_; uint8_t v___y_1550_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg(v_jobs_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_);
v___y_1549_ = _res.v0;
v___y_1550_ = _res.v1;
}
if (v___y_1550_ == 0)
{
lean_object* v_snd_1551_; uint8_t v_tag_1552_; 
v_snd_1551_ = lean_ctor_get(v___y_1549_, 1);
lean_inc(v_snd_1551_);
lean_dec(v___y_1549_);
v_tag_1552_ = 0;
struct lean_results_1 _res = {v_snd_1551_, v_tag_1552_};
return _res;
}
else
{
uint8_t v_tag_1553_; 
v_tag_1553_ = 1;
struct lean_results_1 _res = {v___y_1549_, v_tag_1553_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedy___redArg___boxed(lean_object* v_jobs_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_){
_start:
{
lean_object* v_res_1562_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterGreedy___redArg(v_jobs_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_, v_a_1560_);
v_res_1562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1562_, 0, _res.v0);
}
lean_dec(v_a_1560_);
lean_dec_ref(v_a_1559_);
lean_dec(v_a_1558_);
lean_dec_ref(v_a_1557_);
lean_dec(v_a_1556_);
lean_dec_ref(v_a_1555_);
return v_res_1562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parIterGreedy(lean_object* v_00_u03b1_1563_, lean_object* v_jobs_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_){
_start:
{
return l_Lean_Elab_Term_TermElabM_parIterGreedy___redArg(v_jobs_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parIterGreedy___boxed(lean_object* v_00_u03b1_1574_, lean_object* v_jobs_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_){
_start:
{
lean_object* v_res_1583_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterGreedy(v_00_u03b1_1574_, v_jobs_1575_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_);
v_res_1583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1583_, 0, _res.v0);
}
lean_dec(v_a_1581_);
lean_dec_ref(v_a_1580_);
lean_dec(v_a_1579_);
lean_dec_ref(v_a_1578_);
lean_dec(v_a_1577_);
lean_dec_ref(v_a_1576_);
return v_res_1583_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg(lean_object* v_x_1584_, lean_object* v_x_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
if (!lean_is_scalar(v_x_1584_))
{
lean_object* v_head_1595_; lean_object* v_tail_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1608_; 
v_head_1595_ = lean_ctor_get(v_x_1584_, 0);
v_tail_1596_ = lean_ctor_get(v_x_1584_, 1);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_x_1584_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1598_ = v_x_1584_;
v_isShared_1599_ = v_isSharedCheck_1608_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_tail_1596_);
lean_inc(v_head_1595_);
lean_dec(v_x_1584_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1608_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___y_1600_; uint8_t v___y_1601_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_asTask_x27___redArg(v_head_1595_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
if (v___y_1601_ == 0)
{
lean_object* v___x_1603_; 
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 1, v_x_1585_);
lean_ctor_set(v___x_1598_, 0, v___y_1600_);
v___x_1603_ = v___x_1598_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___y_1600_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_x_1585_);
v___x_1603_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
v_x_1584_ = v_tail_1596_;
v_x_1585_ = v___x_1603_;
goto _start;
}
}
else
{
uint8_t v_tag_1607_; 
lean_del_object(v___x_1598_);
lean_dec(v_tail_1596_);
lean_dec(v_x_1585_);
v_tag_1607_ = 1;
struct lean_results_1 _res = {v___y_1600_, v_tag_1607_};
return _res;
}
}
}
else
{
lean_object* v___x_1593_; uint8_t v_tag_1594_; 
v___x_1593_ = l_List_reverse___redArg(v_x_1585_);
v_tag_1594_ = 0;
struct lean_results_1 _res = {v___x_1593_, v_tag_1594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg___boxed(lean_object* v_x_1609_, lean_object* v_x_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
lean_object* v_res_1618_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg(v_x_1609_, v_x_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
v_res_1618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1618_, 0, _res.v0);
}
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg(lean_object* v_as_x27_1619_, lean_object* v_b_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
if (!lean_is_scalar(v_as_x27_1619_))
{
lean_object* v_head_1629_; lean_object* v_tail_1630_; lean_object* v_a_1632_; lean_object* v___x_2345__overap_1641_; lean_object* v___x_1642_; 
v_head_1629_ = lean_ctor_get(v_as_x27_1619_, 0);
v_tail_1630_ = lean_ctor_get(v_as_x27_1619_, 1);
lean_inc(v_head_1629_);
v___x_2345__overap_1641_ = lean_task_get_own(v_head_1629_);
lean_inc(v___y_1626_);
lean_inc_ref(v___y_1625_);
lean_inc(v___y_1624_);
lean_inc_ref(v___y_1623_);
lean_inc(v___y_1622_);
lean_inc_ref(v___y_1621_);
v___x_1642_ = lean_apply_7(v___x_2345__overap_1641_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, lean_box(0));
if (lean_ptr_tag(v___x_1642_) == 0)
{
lean_object* v_a_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1656_; 
v_a_1643_ = lean_ctor_get(v___x_1642_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1645_ = v___x_1642_;
v_isShared_1646_ = v_isSharedCheck_1656_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_a_1643_);
lean_dec(v___x_1642_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1656_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___y_1647_; uint8_t v___y_1648_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_saveState___redArg(v___y_1622_, v___y_1624_, v___y_1626_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v___x_1649_; lean_object* v___x_1651_; 
v___x_1649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1649_, 0, v_a_1643_);
lean_ctor_set(v___x_1649_, 1, v___y_1647_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set_tag(v___x_1645_, 1);
lean_ctor_set(v___x_1645_, 0, v___x_1649_);
v___x_1651_ = v___x_1645_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v___x_1649_);
v___x_1651_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
lean_ctor_set(v___x_1652_, 1, v_b_1620_);
v_as_x27_1619_ = v_tail_1630_;
v_b_1620_ = v___x_1652_;
goto _start;
}
}
else
{
lean_del_object(v___x_1645_);
lean_dec(v_a_1643_);
v_a_1632_ = v___y_1647_;
goto v___jp_1631_;
}
}
}
else
{
lean_object* v_a_1657_; 
v_a_1657_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1642_, 1);
v_a_1632_ = v_a_1657_;
goto v___jp_1631_;
}
v___jp_1631_:
{
uint8_t v___x_1633_; 
v___x_1633_ = l_Lean_Exception_isInterrupt(v_a_1632_);
if (v___x_1633_ == 0)
{
uint8_t v___x_1634_; 
lean_inc_ref(v_a_1632_);
v___x_1634_ = l_Lean_Exception_isRuntime(v_a_1632_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1635_, 0, v_a_1632_);
v___x_1636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___x_1635_);
lean_ctor_set(v___x_1636_, 1, v_b_1620_);
v_as_x27_1619_ = v_tail_1630_;
v_b_1620_ = v___x_1636_;
goto _start;
}
else
{
uint8_t v_tag_1639_; 
lean_dec(v_b_1620_);
v_tag_1639_ = 1;
struct lean_results_1 _res = {v_a_1632_, v_tag_1639_};
return _res;
}
}
else
{
uint8_t v_tag_1640_; 
lean_dec(v_b_1620_);
v_tag_1640_ = 1;
struct lean_results_1 _res = {v_a_1632_, v_tag_1640_};
return _res;
}
}
}
else
{
uint8_t v_tag_1628_; 
v_tag_1628_ = 0;
struct lean_results_1 _res = {v_b_1620_, v_tag_1628_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg___boxed(lean_object* v_as_x27_1658_, lean_object* v_b_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v_res_1667_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg(v_as_x27_1658_, v_b_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_);
v_res_1667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1667_, 0, _res.v0);
}
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec_ref(v___y_1660_);
lean_dec(v_as_x27_1658_);
return v_res_1667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par___redArg(lean_object* v_jobs_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___y_1678_; uint8_t v___y_1679_; 
v___x_1676_ = lean_st_ref_get(v_a_1670_);
v___x_1677_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg(v_jobs_1668_, v___x_1677_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
lean_object* v___y_1680_; uint8_t v___y_1681_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg(v___y_1678_, v___x_1677_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
lean_dec(v___y_1678_);
if (v___y_1681_ == 0)
{
lean_object* v___x_1682_; lean_object* v___x_1683_; uint8_t v_tag_1684_; 
v___x_1682_ = lean_st_ref_swap(v_a_1670_, v___x_1676_);
lean_dec(v___x_1682_);
v___x_1683_ = l_List_reverse___redArg(v___y_1680_);
v_tag_1684_ = 0;
struct lean_results_1 _res = {v___x_1683_, v_tag_1684_};
return _res;
}
else
{
lean_dec(v___x_1676_);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
else
{
uint8_t v_tag_1685_; 
lean_dec(v___x_1676_);
v_tag_1685_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1685_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par___redArg___boxed(lean_object* v_jobs_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v_res_1694_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_par___redArg(v_jobs_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_);
v_res_1694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1694_, 0, _res.v0);
}
lean_dec(v_a_1692_);
lean_dec_ref(v_a_1691_);
lean_dec(v_a_1690_);
lean_dec_ref(v_a_1689_);
lean_dec(v_a_1688_);
lean_dec_ref(v_a_1687_);
return v_res_1694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par(lean_object* v_00_u03b1_1695_, lean_object* v_jobs_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_){
_start:
{
return l_Lean_Elab_Term_TermElabM_par___redArg(v_jobs_1696_, v_a_1697_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, v_a_1702_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par___boxed(lean_object* v_00_u03b1_1706_, lean_object* v_jobs_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_){
_start:
{
lean_object* v_res_1715_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_par(v_00_u03b1_1706_, v_jobs_1707_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_);
v_res_1715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1715_, 0, _res.v0);
}
lean_dec(v_a_1713_);
lean_dec_ref(v_a_1712_);
lean_dec(v_a_1711_);
lean_dec_ref(v_a_1710_);
lean_dec(v_a_1709_);
lean_dec_ref(v_a_1708_);
return v_res_1715_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0(lean_object* v_00_u03b1_1716_, lean_object* v_x_1717_, lean_object* v_x_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_){
_start:
{
return l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg(v_x_1717_, v_x_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___boxed(lean_object* v_00_u03b1_1728_, lean_object* v_x_1729_, lean_object* v_x_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0(v_00_u03b1_1728_, v_x_1729_, v_x_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
return v_res_1738_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1(lean_object* v_00_u03b1_1739_, lean_object* v_as_1740_, lean_object* v_as_x27_1741_, lean_object* v_b_1742_, lean_object* v_a_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg(v_as_x27_1741_, v_b_1742_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___boxed(lean_object* v_00_u03b1_1753_, lean_object* v_as_1754_, lean_object* v_as_x27_1755_, lean_object* v_b_1756_, lean_object* v_a_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_){
_start:
{
lean_object* v_res_1765_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1(v_00_u03b1_1753_, v_as_1754_, v_as_x27_1755_, v_b_1756_, v_a_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_);
v_res_1765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1765_, 0, _res.v0);
}
lean_dec(v___y_1763_);
lean_dec_ref(v___y_1762_);
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec(v_as_x27_1755_);
lean_dec(v_as_1754_);
return v_res_1765_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg(lean_object* v_as_x27_1766_, lean_object* v_b_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
if (!lean_is_scalar(v_as_x27_1766_))
{
lean_object* v_head_1776_; lean_object* v_tail_1777_; lean_object* v___x_2012__overap_1778_; lean_object* v___x_1779_; 
v_head_1776_ = lean_ctor_get(v_as_x27_1766_, 0);
v_tail_1777_ = lean_ctor_get(v_as_x27_1766_, 1);
lean_inc(v_head_1776_);
v___x_2012__overap_1778_ = lean_task_get_own(v_head_1776_);
lean_inc(v___y_1773_);
lean_inc_ref(v___y_1772_);
lean_inc(v___y_1771_);
lean_inc_ref(v___y_1770_);
lean_inc(v___y_1769_);
lean_inc_ref(v___y_1768_);
v___x_1779_ = lean_apply_7(v___x_2012__overap_1778_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, lean_box(0));
if (lean_ptr_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1790_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1779_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1782_ = v___x_1779_;
v_isShared_1783_ = v_isSharedCheck_1790_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_a_1780_);
lean_dec(v___x_1779_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1790_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1785_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set_tag(v___x_1782_, 1);
v___x_1785_ = v___x_1782_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_a_1780_);
v___x_1785_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
lean_object* v___x_1786_; 
v___x_1786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1785_);
lean_ctor_set(v___x_1786_, 1, v_b_1767_);
v_as_x27_1766_ = v_tail_1777_;
v_b_1767_ = v___x_1786_;
goto _start;
}
}
}
else
{
lean_object* v_a_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1805_; 
v_a_1791_ = lean_ctor_get(v___x_1779_, 0);
v_isSharedCheck_1805_ = !lean_is_exclusive(v___x_1779_);
if (v_isSharedCheck_1805_ == 0)
{
v___x_1793_ = v___x_1779_;
v_isShared_1794_ = v_isSharedCheck_1805_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_a_1791_);
lean_dec(v___x_1779_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1805_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
uint8_t v___x_1795_; 
v___x_1795_ = l_Lean_Exception_isInterrupt(v_a_1791_);
if (v___x_1795_ == 0)
{
uint8_t v___x_1796_; 
lean_inc(v_a_1791_);
v___x_1796_ = l_Lean_Exception_isRuntime(v_a_1791_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1798_; 
if (v_isShared_1794_ == 0)
{
lean_ctor_set_tag(v___x_1793_, 0);
v___x_1798_ = v___x_1793_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v_a_1791_);
v___x_1798_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
lean_object* v___x_1799_; 
v___x_1799_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1798_);
lean_ctor_set(v___x_1799_, 1, v_b_1767_);
v_as_x27_1766_ = v_tail_1777_;
v_b_1767_ = v___x_1799_;
goto _start;
}
}
else
{
uint8_t v_tag_1803_; 
lean_del_object(v___x_1793_);
lean_dec(v_b_1767_);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v_a_1791_, v_tag_1803_};
return _res;
}
}
else
{
uint8_t v_tag_1804_; 
lean_del_object(v___x_1793_);
lean_dec(v_b_1767_);
v_tag_1804_ = 1;
struct lean_results_1 _res = {v_a_1791_, v_tag_1804_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1775_; 
v_tag_1775_ = 0;
struct lean_results_1 _res = {v_b_1767_, v_tag_1775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg___boxed(lean_object* v_as_x27_1806_, lean_object* v_b_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
lean_object* v_res_1815_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg(v_as_x27_1806_, v_b_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v_res_1815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1815_, 0, _res.v0);
}
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v_as_x27_1806_);
return v_res_1815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par_x27___redArg(lean_object* v_jobs_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_){
_start:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___y_1826_; uint8_t v___y_1827_; 
v___x_1824_ = lean_st_ref_get(v_a_1818_);
v___x_1825_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg(v_jobs_1816_, v___x_1825_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_);
v___y_1826_ = _res.v0;
v___y_1827_ = _res.v1;
}
if (v___y_1827_ == 0)
{
lean_object* v___y_1828_; uint8_t v___y_1829_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg(v___y_1826_, v___x_1825_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_);
v___y_1828_ = _res.v0;
v___y_1829_ = _res.v1;
}
lean_dec(v___y_1826_);
if (v___y_1829_ == 0)
{
lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v_tag_1832_; 
v___x_1830_ = lean_st_ref_swap(v_a_1818_, v___x_1824_);
lean_dec(v___x_1830_);
v___x_1831_ = l_List_reverse___redArg(v___y_1828_);
v_tag_1832_ = 0;
struct lean_results_1 _res = {v___x_1831_, v_tag_1832_};
return _res;
}
else
{
lean_dec(v___x_1824_);
struct lean_results_1 _res = {v___y_1828_, v___y_1829_};
return _res;
}
}
else
{
uint8_t v_tag_1833_; 
lean_dec(v___x_1824_);
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1826_, v_tag_1833_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par_x27___redArg___boxed(lean_object* v_jobs_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_){
_start:
{
lean_object* v_res_1842_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_par_x27___redArg(v_jobs_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec_ref(v_a_1837_);
lean_dec(v_a_1836_);
lean_dec_ref(v_a_1835_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_par_x27(lean_object* v_00_u03b1_1843_, lean_object* v_jobs_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_){
_start:
{
return l_Lean_Elab_Term_TermElabM_par_x27___redArg(v_jobs_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_par_x27___boxed(lean_object* v_00_u03b1_1854_, lean_object* v_jobs_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v_res_1863_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_par_x27(v_00_u03b1_1854_, v_jobs_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_);
v_res_1863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1863_, 0, _res.v0);
}
lean_dec(v_a_1861_);
lean_dec_ref(v_a_1860_);
lean_dec(v_a_1859_);
lean_dec_ref(v_a_1858_);
lean_dec(v_a_1857_);
lean_dec_ref(v_a_1856_);
return v_res_1863_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0(lean_object* v_00_u03b1_1864_, lean_object* v_as_1865_, lean_object* v_as_x27_1866_, lean_object* v_b_1867_, lean_object* v_a_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg(v_as_x27_1866_, v_b_1867_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___boxed(lean_object* v_00_u03b1_1878_, lean_object* v_as_1879_, lean_object* v_as_x27_1880_, lean_object* v_b_1881_, lean_object* v_a_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
lean_object* v_res_1890_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0(v_00_u03b1_1878_, v_as_1879_, v_as_x27_1880_, v_b_1881_, v_a_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v_as_x27_1880_);
lean_dec(v_as_1879_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3(lean_object* v_x_1898_, lean_object* v_x_1899_){
_start:
{
if (!lean_is_scalar(v_x_1899_))
{
lean_object* v_head_1900_; lean_object* v_tail_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1923_; 
v_head_1900_ = lean_ctor_get(v_x_1899_, 0);
v_tail_1901_ = lean_ctor_get(v_x_1899_, 1);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_x_1899_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1903_ = v_x_1899_;
v_isShared_1904_ = v_isSharedCheck_1923_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_tail_1901_);
lean_inc(v_head_1900_);
lean_dec(v_x_1899_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1923_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v_before_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1921_; 
v_before_1905_ = lean_ctor_get(v_head_1900_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v_head_1900_);
if (v_isSharedCheck_1921_ == 0)
{
lean_object* v_unused_1922_; 
v_unused_1922_ = lean_ctor_get(v_head_1900_, 1);
lean_dec(v_unused_1922_);
v___x_1907_ = v_head_1900_;
v_isShared_1908_ = v_isSharedCheck_1921_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_before_1905_);
lean_dec(v_head_1900_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1921_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v___x_1909_; lean_object* v___x_1911_; 
v___x_1909_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__0));
if (v_isShared_1908_ == 0)
{
lean_ctor_set_tag(v___x_1907_, 8);
lean_ctor_set(v___x_1907_, 1, v___x_1909_);
lean_ctor_set(v___x_1907_, 0, v_x_1898_);
v___x_1911_ = v___x_1907_;
goto v_reusejp_1910_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_x_1898_);
lean_ctor_set(v_reuseFailAlloc_1920_, 1, v___x_1909_);
v___x_1911_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1910_;
}
v_reusejp_1910_:
{
lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1912_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__3));
if (v_isShared_1904_ == 0)
{
lean_ctor_set_tag(v___x_1903_, 8);
lean_ctor_set(v___x_1903_, 1, v___x_1912_);
lean_ctor_set(v___x_1903_, 0, v___x_1911_);
v___x_1914_ = v___x_1903_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___x_1911_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v___x_1912_);
v___x_1914_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1915_ = l_Lean_MessageData_ofSyntax(v_before_1905_);
v___x_1916_ = l_Lean_indentD(v___x_1915_);
v___x_1917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1914_);
lean_ctor_set(v___x_1917_, 1, v___x_1916_);
v_x_1898_ = v___x_1917_;
v_x_1899_ = v_tail_1901_;
goto _start;
}
}
}
}
}
else
{
return v_x_1898_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__2(lean_object* v_opts_1924_, lean_object* v_opt_1925_){
_start:
{
lean_object* v_name_1926_; lean_object* v_defValue_1927_; lean_object* v_map_1928_; lean_object* v___x_1929_; 
v_name_1926_ = lean_ctor_get(v_opt_1925_, 0);
v_defValue_1927_ = lean_ctor_get(v_opt_1925_, 1);
v_map_1928_ = lean_ctor_get(v_opts_1924_, 0);
v___x_1929_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1928_, v_name_1926_);
if (!lean_is_scalar(v___x_1929_))
{
lean_object* v_val_1931_; 
v_val_1931_ = lean_ctor_get(v___x_1929_, 0);
lean_inc(v_val_1931_);
lean_dec_ref_known(v___x_1929_, 1);
if (lean_obj_tag(v_val_1931_) == 1)
{
uint8_t v_v_1932_; 
v_v_1932_ = lean_ctor_get_uint8(v_val_1931_, 0);
lean_dec_ref_known(v_val_1931_, 0);
return v_v_1932_;
}
else
{
uint8_t v___x_1933_; 
lean_dec(v_val_1931_);
v___x_1933_ = lean_unbox(v_defValue_1927_);
return v___x_1933_;
}
}
else
{
uint8_t v___x_1930_; 
v___x_1930_ = lean_unbox(v_defValue_1927_);
return v___x_1930_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__2___boxed(lean_object* v_opts_1934_, lean_object* v_opt_1935_){
_start:
{
uint8_t v_res_1936_; lean_object* v_r_1937_; 
v_res_1936_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__2(v_opts_1934_, v_opt_1935_);
lean_dec_ref(v_opt_1935_);
lean_dec_ref(v_opts_1934_);
v_r_1937_ = lean_box(v_res_1936_);
return v_r_1937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg(lean_object* v_msgData_1943_, lean_object* v_macroStack_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; uint8_t v___x_1949_; 
v___x_1947_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1945_);
v___x_1948_ = l_Lean_Elab_pp_macroStack;
v___x_1949_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__2(v___x_1947_, v___x_1948_);
lean_dec_ref(v___x_1947_);
if (v___x_1949_ == 0)
{
uint8_t v_tag_1950_; 
lean_dec(v_macroStack_1944_);
v_tag_1950_ = 0;
struct lean_results_1 _res = {v_msgData_1943_, v_tag_1950_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1944_))
{
lean_object* v_head_1952_; lean_object* v_after_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1968_; 
v_head_1952_ = lean_ctor_get(v_macroStack_1944_, 0);
lean_inc(v_head_1952_);
v_after_1953_ = lean_ctor_get(v_head_1952_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v_head_1952_);
if (v_isSharedCheck_1968_ == 0)
{
lean_object* v_unused_1969_; 
v_unused_1969_ = lean_ctor_get(v_head_1952_, 0);
lean_dec(v_unused_1969_);
v___x_1955_ = v_head_1952_;
v_isShared_1956_ = v_isSharedCheck_1968_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_after_1953_);
lean_dec(v_head_1952_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1968_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1957_; lean_object* v___x_1959_; 
v___x_1957_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3___closed__0));
if (v_isShared_1956_ == 0)
{
lean_ctor_set_tag(v___x_1955_, 8);
lean_ctor_set(v___x_1955_, 1, v___x_1957_);
lean_ctor_set(v___x_1955_, 0, v_msgData_1943_);
v___x_1959_ = v___x_1955_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_msgData_1943_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v___x_1957_);
v___x_1959_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v_msgData_1964_; lean_object* v___x_1965_; uint8_t v_tag_1966_; 
v___x_1960_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___closed__2));
v___x_1961_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = l_Lean_MessageData_ofSyntax(v_after_1953_);
v___x_1963_ = l_Lean_indentD(v___x_1962_);
v_msgData_1964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1964_, 0, v___x_1961_);
lean_ctor_set(v_msgData_1964_, 1, v___x_1963_);
v___x_1965_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1_spec__3(v_msgData_1964_, v_macroStack_1944_);
v_tag_1966_ = 0;
struct lean_results_1 _res = {v___x_1965_, v_tag_1966_};
return _res;
}
}
}
else
{
uint8_t v_tag_1951_; 
v_tag_1951_ = 0;
struct lean_results_1 _res = {v_msgData_1943_, v_tag_1951_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg___boxed(lean_object* v_msgData_1970_, lean_object* v_macroStack_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg(v_msgData_1970_, v_macroStack_1971_, v___y_1972_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec_ref(v___y_1972_);
return v_res_1974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg(lean_object* v_msg_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
lean_object* v_ref_1983_; lean_object* v_macroStack_1984_; lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; lean_object* v___y_1988_; uint8_t v___y_1989_; lean_object* v___x_1990_; uint8_t v_tag_1991_; 
v_ref_1983_ = lean_ctor_get(v___y_1980_, 2);
v_macroStack_1984_ = lean_ctor_get(v___y_1976_, 1);
v___x_1985_ = l_Lean_Elab_getBetterRef(v_ref_1983_, v_macroStack_1984_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1(v_msg_1975_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
lean_inc(v_macroStack_1984_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg(v___y_1986_, v_macroStack_1984_, v___y_1980_);
v___y_1988_ = _res.v0;
v___y_1989_ = _res.v1;
}
v___x_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1990_, 0, v___x_1985_);
lean_ctor_set(v___x_1990_, 1, v___y_1988_);
v_tag_1991_ = 1;
struct lean_results_1 _res = {v___x_1990_, v_tag_1991_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg___boxed(lean_object* v_msg_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
lean_object* v_res_2000_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg(v_msg_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
v_res_2000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2000_, 0, _res.v0);
}
lean_dec(v___y_1998_);
lean_dec_ref(v___y_1997_);
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
return v_res_2000_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0(lean_object* v_a_2001_, lean_object* v___x_2002_, lean_object* v_____r_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_){
_start:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; uint8_t v_tag_2014_; 
v___x_2011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2011_, 0, v_a_2001_);
v___x_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2011_);
lean_ctor_set(v___x_2012_, 1, v___x_2002_);
v___x_2013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2012_);
v_tag_2014_ = 0;
struct lean_results_1 _res = {v___x_2013_, v_tag_2014_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0___boxed(lean_object* v_a_2015_, lean_object* v___x_2016_, lean_object* v_____r_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v_res_2025_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0(v_a_2015_, v___x_2016_, v_____r_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
v_res_2025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2025_, 0, _res.v0);
}
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
return v_res_2025_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg(uint8_t v_cancel_2026_, lean_object* v_fst_2027_, lean_object* v_a_2028_, lean_object* v_b_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
if (!lean_is_scalar(v_a_2028_))
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v_fst_2041_; lean_object* v_snd_2042_; lean_object* v___y_2044_; lean_object* v___x_2053_; 
lean_dec_ref(v_b_2029_);
v___x_2038_ = lean_box(0);
v___x_2039_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
v___x_2040_ = l_IO_waitAny_x27___redArg(v_a_2028_);
v_fst_2041_ = lean_ctor_get(v___x_2040_, 0);
lean_inc(v_fst_2041_);
v_snd_2042_ = lean_ctor_get(v___x_2040_, 1);
lean_inc(v_snd_2042_);
lean_dec_ref(v___x_2040_);
lean_inc(v___y_2035_);
lean_inc_ref(v___y_2034_);
lean_inc(v___y_2033_);
lean_inc_ref(v___y_2032_);
lean_inc(v___y_2031_);
lean_inc_ref(v___y_2030_);
v___x_2053_ = lean_apply_7(v_fst_2041_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, lean_box(0));
if (lean_ptr_tag(v___x_2053_) == 0)
{
if (v_cancel_2026_ == 0)
{
lean_object* v_a_2054_; lean_object* v___x_2055_; 
v_a_2054_ = lean_ctor_get(v___x_2053_, 0);
lean_inc(v_a_2054_);
lean_dec_ref_known(v___x_2053_, 1);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0(v_a_2054_, v___x_2038_, v___x_2038_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
v___x_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2055_, 0, _res.v0);
}
v___y_2044_ = v___x_2055_;
goto v___jp_2043_;
}
else
{
lean_object* v_a_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
v_a_2056_ = lean_ctor_get(v___x_2053_, 0);
lean_inc(v_a_2056_);
lean_dec_ref_known(v___x_2053_, 1);
lean_inc_ref(v_fst_2027_);
v___x_2057_ = lean_apply_1(v_fst_2027_, lean_box(0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___lam__0(v_a_2056_, v___x_2038_, v___x_2057_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
v___x_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2058_, 0, _res.v0);
}
v___y_2044_ = v___x_2058_;
goto v___jp_2043_;
}
}
else
{
lean_object* v_a_2059_; uint8_t v___x_2060_; 
v_a_2059_ = lean_ctor_get(v___x_2053_, 0);
lean_inc(v_a_2059_);
lean_dec_ref_known(v___x_2053_, 1);
v___x_2060_ = l_Lean_Exception_isInterrupt(v_a_2059_);
if (v___x_2060_ == 0)
{
uint8_t v___x_2061_; 
lean_inc(v_a_2059_);
v___x_2061_ = l_Lean_Exception_isRuntime(v_a_2059_);
if (v___x_2061_ == 0)
{
lean_dec(v_a_2059_);
v_a_2028_ = v_snd_2042_;
v_b_2029_ = v___x_2039_;
goto _start;
}
else
{
uint8_t v_tag_2064_; 
lean_dec(v_snd_2042_);
lean_dec_ref(v_fst_2027_);
v_tag_2064_ = 1;
struct lean_results_1 _res = {v_a_2059_, v_tag_2064_};
return _res;
}
}
else
{
uint8_t v_tag_2065_; 
lean_dec(v_snd_2042_);
lean_dec_ref(v_fst_2027_);
v_tag_2065_ = 1;
struct lean_results_1 _res = {v_a_2059_, v_tag_2065_};
return _res;
}
}
v___jp_2043_:
{
if (lean_ptr_tag(v___y_2044_) == 0)
{
lean_object* v_a_2045_; 
v_a_2045_ = lean_ctor_get(v___y_2044_, 0);
lean_inc(v_a_2045_);
lean_dec_ref_known(v___y_2044_, 1);
if (lean_obj_tag(v_a_2045_) == 0)
{
lean_object* v_a_2046_; uint8_t v_tag_2047_; 
lean_dec(v_snd_2042_);
lean_dec_ref(v_fst_2027_);
v_a_2046_ = lean_ctor_get(v_a_2045_, 0);
lean_inc(v_a_2046_);
lean_dec_ref_known(v_a_2045_, 1);
v_tag_2047_ = 0;
struct lean_results_1 _res = {v_a_2046_, v_tag_2047_};
return _res;
}
else
{
lean_object* v_a_2048_; 
v_a_2048_ = lean_ctor_get(v_a_2045_, 0);
lean_inc(v_a_2048_);
lean_dec_ref_known(v_a_2045_, 1);
v_a_2028_ = v_snd_2042_;
v_b_2029_ = v_a_2048_;
goto _start;
}
}
else
{
lean_object* v_a_2051_; uint8_t v_tag_2052_; 
lean_dec(v_snd_2042_);
lean_dec_ref(v_fst_2027_);
v_a_2051_ = lean_ctor_get(v___y_2044_, 0);
lean_inc(v_a_2051_);
lean_dec_ref_known(v___y_2044_, 1);
v_tag_2052_ = 1;
struct lean_results_1 _res = {v_a_2051_, v_tag_2052_};
return _res;
}
}
}
else
{
uint8_t v_tag_2037_; 
lean_dec_ref(v_fst_2027_);
v_tag_2037_ = 0;
struct lean_results_1 _res = {v_b_2029_, v_tag_2037_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg___boxed(lean_object* v_cancel_2066_, lean_object* v_fst_2067_, lean_object* v_a_2068_, lean_object* v_b_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
uint8_t v_cancel_boxed_2077_; lean_object* v_res_2078_; 
v_cancel_boxed_2077_ = lean_unbox(v_cancel_2066_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg(v_cancel_boxed_2077_, v_fst_2067_, v_a_2068_, v_b_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parFirst___redArg(lean_object* v_jobs_2079_, uint8_t v_cancel_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v___y_2088_; uint8_t v___y_2089_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg(v_jobs_2079_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
if (v___y_2089_ == 0)
{
lean_object* v_fst_2090_; lean_object* v_snd_2091_; lean_object* v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
v_fst_2090_ = lean_ctor_get(v___y_2088_, 0);
lean_inc(v_fst_2090_);
v_snd_2091_ = lean_ctor_get(v___y_2088_, 1);
lean_inc(v_snd_2091_);
lean_dec(v___y_2088_);
v___x_2092_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg(v_cancel_2080_, v_fst_2090_, v_snd_2091_, v___x_2092_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
lean_object* v_fst_2095_; 
v_fst_2095_ = lean_ctor_get(v___y_2093_, 0);
lean_inc(v_fst_2095_);
lean_dec(v___y_2093_);
if (!lean_is_scalar(v_fst_2095_))
{
lean_object* v_val_2099_; uint8_t v_tag_2100_; 
v_val_2099_ = lean_ctor_get(v_fst_2095_, 0);
lean_inc(v_val_2099_);
lean_dec_ref_known(v_fst_2095_, 1);
v_tag_2100_ = 0;
struct lean_results_1 _res = {v_val_2099_, v_tag_2100_};
return _res;
}
else
{
lean_object* v___x_2096_; 
v___x_2096_ = lean_obj_once(&l_Lean_Core_CoreM_parFirst___redArg___closed__1, &l_Lean_Core_CoreM_parFirst___redArg___closed__1_once, _init_l_Lean_Core_CoreM_parFirst___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg(v___x_2096_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_);
}
}
else
{
uint8_t v_tag_2101_; 
v_tag_2101_ = 1;
struct lean_results_1 _res = {v___y_2093_, v_tag_2101_};
return _res;
}
}
else
{
uint8_t v_tag_2102_; 
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2088_, v_tag_2102_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parFirst___redArg___boxed(lean_object* v_jobs_2103_, lean_object* v_cancel_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_){
_start:
{
uint8_t v_cancel_boxed_2112_; lean_object* v_res_2113_; 
v_cancel_boxed_2112_ = lean_unbox(v_cancel_2104_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parFirst___redArg(v_jobs_2103_, v_cancel_boxed_2112_, v_a_2105_, v_a_2106_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_);
v_res_2113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2113_, 0, _res.v0);
}
lean_dec(v_a_2110_);
lean_dec_ref(v_a_2109_);
lean_dec(v_a_2108_);
lean_dec_ref(v_a_2107_);
lean_dec(v_a_2106_);
lean_dec_ref(v_a_2105_);
return v_res_2113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_TermElabM_parFirst(lean_object* v_00_u03b1_2114_, lean_object* v_jobs_2115_, uint8_t v_cancel_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_){
_start:
{
return l_Lean_Elab_Term_TermElabM_parFirst___redArg(v_jobs_2115_, v_cancel_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_, v_a_2122_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_TermElabM_parFirst___boxed(lean_object* v_00_u03b1_2126_, lean_object* v_jobs_2127_, lean_object* v_cancel_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_){
_start:
{
uint8_t v_cancel_boxed_2136_; lean_object* v_res_2137_; 
v_cancel_boxed_2136_ = lean_unbox(v_cancel_2128_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_parFirst(v_00_u03b1_2126_, v_jobs_2127_, v_cancel_boxed_2136_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec(v_a_2134_);
lean_dec_ref(v_a_2133_);
lean_dec(v_a_2132_);
lean_dec_ref(v_a_2131_);
lean_dec(v_a_2130_);
lean_dec_ref(v_a_2129_);
return v_res_2137_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0(lean_object* v_00_u03b1_2138_, uint8_t v_cancel_2139_, lean_object* v_fst_2140_, lean_object* v_inst_2141_, lean_object* v_R_2142_, lean_object* v_a_2143_, lean_object* v_b_2144_, lean_object* v_c_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg(v_cancel_2139_, v_fst_2140_, v_a_2143_, v_b_2144_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___boxed(lean_object* v_00_u03b1_2155_, lean_object* v_cancel_2156_, lean_object* v_fst_2157_, lean_object* v_inst_2158_, lean_object* v_R_2159_, lean_object* v_a_2160_, lean_object* v_b_2161_, lean_object* v_c_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
uint8_t v_cancel_boxed_2170_; lean_object* v_res_2171_; 
v_cancel_boxed_2170_ = lean_unbox(v_cancel_2156_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0(v_00_u03b1_2155_, v_cancel_boxed_2170_, v_fst_2157_, v_inst_2158_, v_R_2159_, v_a_2160_, v_b_2161_, v_c_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_);
v_res_2171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2171_, 0, _res.v0);
}
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
return v_res_2171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1(lean_object* v_00_u03b1_2172_, lean_object* v_msg_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___redArg(v_msg_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1___boxed(lean_object* v_00_u03b1_2183_, lean_object* v_msg_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v_res_2192_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1(v_00_u03b1_2183_, v_msg_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_);
v_res_2192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2192_, 0, _res.v0);
}
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
lean_dec(v___y_2186_);
lean_dec_ref(v___y_2185_);
return v_res_2192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1(lean_object* v_msgData_2193_, lean_object* v_macroStack_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___redArg(v_msgData_2193_, v_macroStack_2194_, v___y_2199_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1___boxed(lean_object* v_msgData_2204_, lean_object* v_macroStack_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v_res_2213_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1_spec__1(v_msgData_2204_, v_macroStack_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v_res_2213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2213_, 0, _res.v0);
}
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
return v_res_2213_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg(lean_object* v_x_2214_, lean_object* v_x_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
if (!lean_is_scalar(v_x_2214_))
{
lean_object* v_head_2227_; lean_object* v_tail_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2240_; 
v_head_2227_ = lean_ctor_get(v_x_2214_, 0);
v_tail_2228_ = lean_ctor_get(v_x_2214_, 1);
v_isSharedCheck_2240_ = !lean_is_exclusive(v_x_2214_);
if (v_isSharedCheck_2240_ == 0)
{
v___x_2230_ = v_x_2214_;
v_isShared_2231_ = v_isSharedCheck_2240_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_tail_2228_);
lean_inc(v_head_2227_);
lean_dec(v_x_2214_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2240_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
lean_object* v___y_2232_; uint8_t v___y_2233_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask___redArg(v_head_2227_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
if (v___y_2233_ == 0)
{
lean_object* v___x_2235_; 
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 1, v_x_2215_);
lean_ctor_set(v___x_2230_, 0, v___y_2232_);
v___x_2235_ = v___x_2230_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___y_2232_);
lean_ctor_set(v_reuseFailAlloc_2238_, 1, v_x_2215_);
v___x_2235_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
v_x_2214_ = v_tail_2228_;
v_x_2215_ = v___x_2235_;
goto _start;
}
}
else
{
uint8_t v_tag_2239_; 
lean_del_object(v___x_2230_);
lean_dec(v_tail_2228_);
lean_dec(v_x_2215_);
v_tag_2239_ = 1;
struct lean_results_1 _res = {v___y_2232_, v_tag_2239_};
return _res;
}
}
}
else
{
lean_object* v___x_2225_; uint8_t v_tag_2226_; 
v___x_2225_ = l_List_reverse___redArg(v_x_2215_);
v_tag_2226_ = 0;
struct lean_results_1 _res = {v___x_2225_, v_tag_2226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg___boxed(lean_object* v_x_2241_, lean_object* v_x_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_res_2252_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg(v_x_2241_, v_x_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_);
v_res_2252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2252_, 0, _res.v0);
}
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
return v_res_2252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg(lean_object* v_jobs_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
lean_object* v___x_2263_; lean_object* v___y_2264_; uint8_t v___y_2265_; 
v___x_2263_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg(v_jobs_2253_, v___x_2263_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_);
v___y_2264_ = _res.v0;
v___y_2265_ = _res.v1;
}
if (v___y_2265_ == 0)
{
lean_object* v___x_2266_; lean_object* v_fst_2267_; lean_object* v_snd_2268_; lean_object* v___x_2270_; uint8_t v_isShared_2271_; uint8_t v_isSharedCheck_2277_; 
v___x_2266_ = l_List_unzipTR___redArg(v___y_2264_);
v_fst_2267_ = lean_ctor_get(v___x_2266_, 0);
v_snd_2268_ = lean_ctor_get(v___x_2266_, 1);
v_isSharedCheck_2277_ = !lean_is_exclusive(v___x_2266_);
if (v_isSharedCheck_2277_ == 0)
{
v___x_2270_ = v___x_2266_;
v_isShared_2271_ = v_isSharedCheck_2277_;
goto v_resetjp_2269_;
}
else
{
lean_inc(v_snd_2268_);
lean_inc(v_fst_2267_);
lean_dec(v___x_2266_);
v___x_2270_ = lean_box(0);
v_isShared_2271_ = v_isSharedCheck_2277_;
goto v_resetjp_2269_;
}
v_resetjp_2269_:
{
lean_object* v___x_2272_; lean_object* v___x_2274_; 
v___x_2272_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_2272_, 0, v_fst_2267_);
if (v_isShared_2271_ == 0)
{
lean_ctor_set(v___x_2270_, 0, v___x_2272_);
v___x_2274_ = v___x_2270_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2276_; 
v_reuseFailAlloc_2276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2276_, 0, v___x_2272_);
lean_ctor_set(v_reuseFailAlloc_2276_, 1, v_snd_2268_);
v___x_2274_ = v_reuseFailAlloc_2276_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
uint8_t v_tag_2275_; 
v_tag_2275_ = 0;
struct lean_results_1 _res = {v___x_2274_, v_tag_2275_};
return _res;
}
}
}
else
{
uint8_t v_tag_2278_; 
v_tag_2278_ = 1;
struct lean_results_1 _res = {v___y_2264_, v_tag_2278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg___boxed(lean_object* v_jobs_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_){
_start:
{
lean_object* v_res_2289_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg(v_jobs_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_);
v_res_2289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2289_, 0, _res.v0);
}
lean_dec(v_a_2287_);
lean_dec_ref(v_a_2286_);
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec_ref(v_a_2282_);
lean_dec(v_a_2281_);
lean_dec_ref(v_a_2280_);
return v_res_2289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterWithCancel(lean_object* v_00_u03b1_2290_, lean_object* v_jobs_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg(v_jobs_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterWithCancel___boxed(lean_object* v_00_u03b1_2303_, lean_object* v_jobs_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_){
_start:
{
lean_object* v_res_2314_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterWithCancel(v_00_u03b1_2303_, v_jobs_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_, v_a_2312_);
v_res_2314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2314_, 0, _res.v0);
}
lean_dec(v_a_2312_);
lean_dec_ref(v_a_2311_);
lean_dec(v_a_2310_);
lean_dec_ref(v_a_2309_);
lean_dec(v_a_2308_);
lean_dec_ref(v_a_2307_);
lean_dec(v_a_2306_);
lean_dec_ref(v_a_2305_);
return v_res_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0(lean_object* v_00_u03b1_2315_, lean_object* v_x_2316_, lean_object* v_x_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
return l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg(v_x_2316_, v_x_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___boxed(lean_object* v_00_u03b1_2329_, lean_object* v_x_2330_, lean_object* v_x_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v_res_2341_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0(v_00_u03b1_2329_, v_x_2330_, v_x_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
v_res_2341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2341_, 0, _res.v0);
}
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
return v_res_2341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIter___redArg(lean_object* v_jobs_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v___y_2352_; uint8_t v___y_2353_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg(v_jobs_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_);
v___y_2352_ = _res.v0;
v___y_2353_ = _res.v1;
}
if (v___y_2353_ == 0)
{
lean_object* v_snd_2354_; uint8_t v_tag_2355_; 
v_snd_2354_ = lean_ctor_get(v___y_2352_, 1);
lean_inc(v_snd_2354_);
lean_dec(v___y_2352_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v_snd_2354_, v_tag_2355_};
return _res;
}
else
{
uint8_t v_tag_2356_; 
v_tag_2356_ = 1;
struct lean_results_1 _res = {v___y_2352_, v_tag_2356_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIter___redArg___boxed(lean_object* v_jobs_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_){
_start:
{
lean_object* v_res_2367_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIter___redArg(v_jobs_2357_, v_a_2358_, v_a_2359_, v_a_2360_, v_a_2361_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_);
v_res_2367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2367_, 0, _res.v0);
}
lean_dec(v_a_2365_);
lean_dec_ref(v_a_2364_);
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_a_2361_);
lean_dec_ref(v_a_2360_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
return v_res_2367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIter(lean_object* v_00_u03b1_2368_, lean_object* v_jobs_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_parIter___redArg(v_jobs_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIter___boxed(lean_object* v_00_u03b1_2381_, lean_object* v_jobs_2382_, lean_object* v_a_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_){
_start:
{
lean_object* v_res_2392_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIter(v_00_u03b1_2381_, v_jobs_2382_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
v_res_2392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2392_, 0, _res.v0);
}
lean_dec(v_a_2390_);
lean_dec_ref(v_a_2389_);
lean_dec(v_a_2388_);
lean_dec_ref(v_a_2387_);
lean_dec(v_a_2386_);
lean_dec_ref(v_a_2385_);
lean_dec(v_a_2384_);
lean_dec_ref(v_a_2383_);
return v_res_2392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg(lean_object* v_jobs_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_){
_start:
{
lean_object* v___x_2403_; lean_object* v___y_2404_; uint8_t v___y_2405_; 
v___x_2403_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg(v_jobs_2393_, v___x_2403_, v_a_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v___y_2404_ = _res.v0;
v___y_2405_ = _res.v1;
}
if (v___y_2405_ == 0)
{
lean_object* v___x_2406_; lean_object* v_fst_2407_; lean_object* v_snd_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2417_; 
v___x_2406_ = l_List_unzipTR___redArg(v___y_2404_);
v_fst_2407_ = lean_ctor_get(v___x_2406_, 0);
v_snd_2408_ = lean_ctor_get(v___x_2406_, 1);
v_isSharedCheck_2417_ = !lean_is_exclusive(v___x_2406_);
if (v_isSharedCheck_2417_ == 0)
{
v___x_2410_ = v___x_2406_;
v_isShared_2411_ = v_isSharedCheck_2417_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_snd_2408_);
lean_inc(v_fst_2407_);
lean_dec(v___x_2406_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2417_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v___x_2412_; lean_object* v___x_2414_; 
v___x_2412_ = lean_alloc_closure((void*)(l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed), 2, 1);
lean_closure_set(v___x_2412_, 0, v_fst_2407_);
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 0, v___x_2412_);
v___x_2414_ = v___x_2410_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v___x_2412_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v_snd_2408_);
v___x_2414_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
uint8_t v_tag_2415_; 
v_tag_2415_ = 0;
struct lean_results_1 _res = {v___x_2414_, v_tag_2415_};
return _res;
}
}
}
else
{
uint8_t v_tag_2418_; 
v_tag_2418_ = 1;
struct lean_results_1 _res = {v___y_2404_, v_tag_2418_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg___boxed(lean_object* v_jobs_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_){
_start:
{
lean_object* v_res_2429_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg(v_jobs_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_);
v_res_2429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2429_, 0, _res.v0);
}
lean_dec(v_a_2427_);
lean_dec_ref(v_a_2426_);
lean_dec(v_a_2425_);
lean_dec_ref(v_a_2424_);
lean_dec(v_a_2423_);
lean_dec_ref(v_a_2422_);
lean_dec(v_a_2421_);
lean_dec_ref(v_a_2420_);
return v_res_2429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel(lean_object* v_00_u03b1_2430_, lean_object* v_jobs_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg(v_jobs_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___boxed(lean_object* v_00_u03b1_2443_, lean_object* v_jobs_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_){
_start:
{
lean_object* v_res_2454_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel(v_00_u03b1_2443_, v_jobs_2444_, v_a_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_);
v_res_2454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2454_, 0, _res.v0);
}
lean_dec(v_a_2452_);
lean_dec_ref(v_a_2451_);
lean_dec(v_a_2450_);
lean_dec_ref(v_a_2449_);
lean_dec(v_a_2448_);
lean_dec_ref(v_a_2447_);
lean_dec(v_a_2446_);
lean_dec_ref(v_a_2445_);
return v_res_2454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedy___redArg(lean_object* v_jobs_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_){
_start:
{
lean_object* v___y_2465_; uint8_t v___y_2466_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg(v_jobs_2455_, v_a_2456_, v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_);
v___y_2465_ = _res.v0;
v___y_2466_ = _res.v1;
}
if (v___y_2466_ == 0)
{
lean_object* v_snd_2467_; uint8_t v_tag_2468_; 
v_snd_2467_ = lean_ctor_get(v___y_2465_, 1);
lean_inc(v_snd_2467_);
lean_dec(v___y_2465_);
v_tag_2468_ = 0;
struct lean_results_1 _res = {v_snd_2467_, v_tag_2468_};
return _res;
}
else
{
uint8_t v_tag_2469_; 
v_tag_2469_ = 1;
struct lean_results_1 _res = {v___y_2465_, v_tag_2469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedy___redArg___boxed(lean_object* v_jobs_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_){
_start:
{
lean_object* v_res_2480_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterGreedy___redArg(v_jobs_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
v_res_2480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2480_, 0, _res.v0);
}
lean_dec(v_a_2478_);
lean_dec_ref(v_a_2477_);
lean_dec(v_a_2476_);
lean_dec_ref(v_a_2475_);
lean_dec(v_a_2474_);
lean_dec_ref(v_a_2473_);
lean_dec(v_a_2472_);
lean_dec_ref(v_a_2471_);
return v_res_2480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parIterGreedy(lean_object* v_00_u03b1_2481_, lean_object* v_jobs_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_parIterGreedy___redArg(v_jobs_2482_, v_a_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parIterGreedy___boxed(lean_object* v_00_u03b1_2494_, lean_object* v_jobs_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_, lean_object* v_a_2504_){
_start:
{
lean_object* v_res_2505_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterGreedy(v_00_u03b1_2494_, v_jobs_2495_, v_a_2496_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
v_res_2505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2505_, 0, _res.v0);
}
lean_dec(v_a_2503_);
lean_dec_ref(v_a_2502_);
lean_dec(v_a_2501_);
lean_dec_ref(v_a_2500_);
lean_dec(v_a_2499_);
lean_dec_ref(v_a_2498_);
lean_dec(v_a_2497_);
lean_dec_ref(v_a_2496_);
return v_res_2505_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg(lean_object* v_as_x27_2506_, lean_object* v_b_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_){
_start:
{
if (!lean_is_scalar(v_as_x27_2506_))
{
lean_object* v_head_2518_; lean_object* v_tail_2519_; lean_object* v___y_2520_; uint8_t v___y_2521_; 
v_head_2518_ = lean_ctor_get(v_as_x27_2506_, 0);
v_tail_2519_ = lean_ctor_get(v_as_x27_2506_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_2509_, v___y_2511_, v___y_2513_, v___y_2515_);
v___y_2520_ = _res.v0;
v___y_2521_ = _res.v1;
}
if (v___y_2521_ == 0)
{
lean_object* v_a_2523_; lean_object* v___x_2056__overap_2535_; lean_object* v___x_2536_; 
lean_inc(v_head_2518_);
v___x_2056__overap_2535_ = lean_task_get_own(v_head_2518_);
lean_inc(v___y_2515_);
lean_inc_ref(v___y_2514_);
lean_inc(v___y_2513_);
lean_inc_ref(v___y_2512_);
lean_inc(v___y_2511_);
lean_inc_ref(v___y_2510_);
lean_inc(v___y_2509_);
lean_inc_ref(v___y_2508_);
v___x_2536_ = lean_apply_9(v___x_2056__overap_2535_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, lean_box(0));
if (lean_ptr_tag(v___x_2536_) == 0)
{
lean_object* v_a_2537_; lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2550_; 
v_a_2537_ = lean_ctor_get(v___x_2536_, 0);
v_isSharedCheck_2550_ = !lean_is_exclusive(v___x_2536_);
if (v_isSharedCheck_2550_ == 0)
{
v___x_2539_ = v___x_2536_;
v_isShared_2540_ = v_isSharedCheck_2550_;
goto v_resetjp_2538_;
}
else
{
lean_inc(v_a_2537_);
lean_dec(v___x_2536_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2550_;
goto v_resetjp_2538_;
}
v_resetjp_2538_:
{
lean_object* v___y_2541_; uint8_t v___y_2542_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_2509_, v___y_2511_, v___y_2513_, v___y_2515_);
v___y_2541_ = _res.v0;
v___y_2542_ = _res.v1;
}
if (v___y_2542_ == 0)
{
lean_object* v___x_2543_; lean_object* v___x_2545_; 
lean_dec(v___y_2520_);
v___x_2543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2543_, 0, v_a_2537_);
lean_ctor_set(v___x_2543_, 1, v___y_2541_);
if (v_isShared_2540_ == 0)
{
lean_ctor_set_tag(v___x_2539_, 1);
lean_ctor_set(v___x_2539_, 0, v___x_2543_);
v___x_2545_ = v___x_2539_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v___x_2543_);
v___x_2545_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
lean_object* v___x_2546_; 
v___x_2546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2545_);
lean_ctor_set(v___x_2546_, 1, v_b_2507_);
v_as_x27_2506_ = v_tail_2519_;
v_b_2507_ = v___x_2546_;
goto _start;
}
}
else
{
lean_del_object(v___x_2539_);
lean_dec(v_a_2537_);
v_a_2523_ = v___y_2541_;
goto v___jp_2522_;
}
}
}
else
{
lean_object* v_a_2551_; 
v_a_2551_ = lean_ctor_get(v___x_2536_, 0);
lean_inc(v_a_2551_);
lean_dec_ref_known(v___x_2536_, 1);
v_a_2523_ = v_a_2551_;
goto v___jp_2522_;
}
v___jp_2522_:
{
uint8_t v___x_2524_; 
v___x_2524_ = l_Lean_Exception_isInterrupt(v_a_2523_);
if (v___x_2524_ == 0)
{
uint8_t v___x_2525_; 
lean_inc_ref(v_a_2523_);
v___x_2525_ = l_Lean_Exception_isRuntime(v_a_2523_);
if (v___x_2525_ == 0)
{
lean_object* v___y_2526_; uint8_t v___y_2527_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_2520_, v___x_2525_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_);
v___y_2526_ = _res.v0;
v___y_2527_ = _res.v1;
}
if (v___y_2527_ == 0)
{
lean_object* v___x_2528_; lean_object* v___x_2529_; 
lean_dec(v___y_2526_);
v___x_2528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2528_, 0, v_a_2523_);
v___x_2529_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
lean_ctor_set(v___x_2529_, 1, v_b_2507_);
v_as_x27_2506_ = v_tail_2519_;
v_b_2507_ = v___x_2529_;
goto _start;
}
else
{
uint8_t v_tag_2532_; 
lean_dec_ref(v_a_2523_);
lean_dec(v_b_2507_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___y_2526_, v_tag_2532_};
return _res;
}
}
else
{
uint8_t v_tag_2533_; 
lean_dec(v___y_2520_);
lean_dec(v_b_2507_);
v_tag_2533_ = 1;
struct lean_results_1 _res = {v_a_2523_, v_tag_2533_};
return _res;
}
}
else
{
uint8_t v_tag_2534_; 
lean_dec(v___y_2520_);
lean_dec(v_b_2507_);
v_tag_2534_ = 1;
struct lean_results_1 _res = {v_a_2523_, v_tag_2534_};
return _res;
}
}
}
else
{
uint8_t v_tag_2552_; 
lean_dec(v_b_2507_);
v_tag_2552_ = 1;
struct lean_results_1 _res = {v___y_2520_, v_tag_2552_};
return _res;
}
}
else
{
uint8_t v_tag_2517_; 
v_tag_2517_ = 0;
struct lean_results_1 _res = {v_b_2507_, v_tag_2517_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg___boxed(lean_object* v_as_x27_2553_, lean_object* v_b_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
lean_object* v_res_2564_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg(v_as_x27_2553_, v_b_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_);
v_res_2564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2564_, 0, _res.v0);
}
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2561_);
lean_dec(v___y_2560_);
lean_dec_ref(v___y_2559_);
lean_dec(v___y_2558_);
lean_dec_ref(v___y_2557_);
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v_as_x27_2553_);
return v_res_2564_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg(lean_object* v_x_2565_, lean_object* v_x_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_){
_start:
{
if (!lean_is_scalar(v_x_2565_))
{
lean_object* v_head_2578_; lean_object* v_tail_2579_; lean_object* v___x_2581_; uint8_t v_isShared_2582_; uint8_t v_isSharedCheck_2591_; 
v_head_2578_ = lean_ctor_get(v_x_2565_, 0);
v_tail_2579_ = lean_ctor_get(v_x_2565_, 1);
v_isSharedCheck_2591_ = !lean_is_exclusive(v_x_2565_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2581_ = v_x_2565_;
v_isShared_2582_ = v_isSharedCheck_2591_;
goto v_resetjp_2580_;
}
else
{
lean_inc(v_tail_2579_);
lean_inc(v_head_2578_);
lean_dec(v_x_2565_);
v___x_2581_ = lean_box(0);
v_isShared_2582_ = v_isSharedCheck_2591_;
goto v_resetjp_2580_;
}
v_resetjp_2580_:
{
lean_object* v___y_2583_; uint8_t v___y_2584_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_asTask_x27___redArg(v_head_2578_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
v___y_2583_ = _res.v0;
v___y_2584_ = _res.v1;
}
if (v___y_2584_ == 0)
{
lean_object* v___x_2586_; 
if (v_isShared_2582_ == 0)
{
lean_ctor_set(v___x_2581_, 1, v_x_2566_);
lean_ctor_set(v___x_2581_, 0, v___y_2583_);
v___x_2586_ = v___x_2581_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___y_2583_);
lean_ctor_set(v_reuseFailAlloc_2589_, 1, v_x_2566_);
v___x_2586_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
v_x_2565_ = v_tail_2579_;
v_x_2566_ = v___x_2586_;
goto _start;
}
}
else
{
uint8_t v_tag_2590_; 
lean_del_object(v___x_2581_);
lean_dec(v_tail_2579_);
lean_dec(v_x_2566_);
v_tag_2590_ = 1;
struct lean_results_1 _res = {v___y_2583_, v_tag_2590_};
return _res;
}
}
}
else
{
lean_object* v___x_2576_; uint8_t v_tag_2577_; 
v___x_2576_ = l_List_reverse___redArg(v_x_2566_);
v_tag_2577_ = 0;
struct lean_results_1 _res = {v___x_2576_, v_tag_2577_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg___boxed(lean_object* v_x_2592_, lean_object* v_x_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_){
_start:
{
lean_object* v_res_2603_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg(v_x_2592_, v_x_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
v_res_2603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2603_, 0, _res.v0);
}
lean_dec(v___y_2601_);
lean_dec_ref(v___y_2600_);
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2595_);
lean_dec_ref(v___y_2594_);
return v_res_2603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par___redArg(lean_object* v_jobs_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___y_2616_; uint8_t v___y_2617_; 
v___x_2614_ = lean_st_ref_get(v_a_2606_);
v___x_2615_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg(v_jobs_2604_, v___x_2615_, v_a_2605_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_, v_a_2612_);
v___y_2616_ = _res.v0;
v___y_2617_ = _res.v1;
}
if (v___y_2617_ == 0)
{
lean_object* v___y_2618_; uint8_t v___y_2619_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg(v___y_2616_, v___x_2615_, v_a_2605_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_, v_a_2612_);
v___y_2618_ = _res.v0;
v___y_2619_ = _res.v1;
}
lean_dec(v___y_2616_);
if (v___y_2619_ == 0)
{
lean_object* v___x_2620_; lean_object* v___x_2621_; uint8_t v_tag_2622_; 
v___x_2620_ = lean_st_ref_swap(v_a_2606_, v___x_2614_);
lean_dec(v___x_2620_);
v___x_2621_ = l_List_reverse___redArg(v___y_2618_);
v_tag_2622_ = 0;
struct lean_results_1 _res = {v___x_2621_, v_tag_2622_};
return _res;
}
else
{
lean_dec(v___x_2614_);
struct lean_results_1 _res = {v___y_2618_, v___y_2619_};
return _res;
}
}
else
{
uint8_t v_tag_2623_; 
lean_dec(v___x_2614_);
v_tag_2623_ = 1;
struct lean_results_1 _res = {v___y_2616_, v_tag_2623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par___redArg___boxed(lean_object* v_jobs_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_){
_start:
{
lean_object* v_res_2634_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_par___redArg(v_jobs_2624_, v_a_2625_, v_a_2626_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_);
v_res_2634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2634_, 0, _res.v0);
}
lean_dec(v_a_2632_);
lean_dec_ref(v_a_2631_);
lean_dec(v_a_2630_);
lean_dec_ref(v_a_2629_);
lean_dec(v_a_2628_);
lean_dec_ref(v_a_2627_);
lean_dec(v_a_2626_);
lean_dec_ref(v_a_2625_);
return v_res_2634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par(lean_object* v_00_u03b1_2635_, lean_object* v_jobs_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_par___redArg(v_jobs_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par___boxed(lean_object* v_00_u03b1_2648_, lean_object* v_jobs_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_){
_start:
{
lean_object* v_res_2659_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_par(v_00_u03b1_2648_, v_jobs_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_, v_a_2657_);
v_res_2659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2659_, 0, _res.v0);
}
lean_dec(v_a_2657_);
lean_dec_ref(v_a_2656_);
lean_dec(v_a_2655_);
lean_dec_ref(v_a_2654_);
lean_dec(v_a_2653_);
lean_dec_ref(v_a_2652_);
lean_dec(v_a_2651_);
lean_dec_ref(v_a_2650_);
return v_res_2659_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0(lean_object* v_00_u03b1_2660_, lean_object* v_x_2661_, lean_object* v_x_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_){
_start:
{
return l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg(v_x_2661_, v_x_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___boxed(lean_object* v_00_u03b1_2674_, lean_object* v_x_2675_, lean_object* v_x_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v_res_2686_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0(v_00_u03b1_2674_, v_x_2675_, v_x_2676_, v___y_2677_, v___y_2678_, v___y_2679_, v___y_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_);
v_res_2686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2686_, 0, _res.v0);
}
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2683_);
lean_dec(v___y_2682_);
lean_dec_ref(v___y_2681_);
lean_dec(v___y_2680_);
lean_dec_ref(v___y_2679_);
lean_dec(v___y_2678_);
lean_dec_ref(v___y_2677_);
return v_res_2686_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1(lean_object* v_00_u03b1_2687_, lean_object* v_as_2688_, lean_object* v_as_x27_2689_, lean_object* v_b_2690_, lean_object* v_a_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg(v_as_x27_2689_, v_b_2690_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___boxed(lean_object* v_00_u03b1_2703_, lean_object* v_as_2704_, lean_object* v_as_x27_2705_, lean_object* v_b_2706_, lean_object* v_a_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
lean_object* v_res_2717_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1(v_00_u03b1_2703_, v_as_2704_, v_as_x27_2705_, v_b_2706_, v_a_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec_ref(v___y_2710_);
lean_dec(v___y_2709_);
lean_dec_ref(v___y_2708_);
lean_dec(v_as_x27_2705_);
lean_dec(v_as_2704_);
return v_res_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg(lean_object* v_as_x27_2718_, lean_object* v_b_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_){
_start:
{
if (!lean_is_scalar(v_as_x27_2718_))
{
lean_object* v_head_2730_; lean_object* v_tail_2731_; lean_object* v___y_2732_; uint8_t v___y_2733_; 
v_head_2730_ = lean_ctor_get(v_as_x27_2718_, 0);
v_tail_2731_ = lean_ctor_get(v_as_x27_2718_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_2721_, v___y_2723_, v___y_2725_, v___y_2727_);
v___y_2732_ = _res.v0;
v___y_2733_ = _res.v1;
}
if (v___y_2733_ == 0)
{
lean_object* v___x_1792__overap_2734_; lean_object* v___x_2735_; 
lean_inc(v_head_2730_);
v___x_1792__overap_2734_ = lean_task_get_own(v_head_2730_);
lean_inc(v___y_2727_);
lean_inc_ref(v___y_2726_);
lean_inc(v___y_2725_);
lean_inc_ref(v___y_2724_);
lean_inc(v___y_2723_);
lean_inc_ref(v___y_2722_);
lean_inc(v___y_2721_);
lean_inc_ref(v___y_2720_);
v___x_2735_ = lean_apply_9(v___x_1792__overap_2734_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, lean_box(0));
if (lean_ptr_tag(v___x_2735_) == 0)
{
lean_object* v_a_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2746_; 
lean_dec(v___y_2732_);
v_a_2736_ = lean_ctor_get(v___x_2735_, 0);
v_isSharedCheck_2746_ = !lean_is_exclusive(v___x_2735_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2738_ = v___x_2735_;
v_isShared_2739_ = v_isSharedCheck_2746_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_a_2736_);
lean_dec(v___x_2735_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2746_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v___x_2741_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set_tag(v___x_2738_, 1);
v___x_2741_ = v___x_2738_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v_a_2736_);
v___x_2741_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
lean_object* v___x_2742_; 
v___x_2742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2741_);
lean_ctor_set(v___x_2742_, 1, v_b_2719_);
v_as_x27_2718_ = v_tail_2731_;
v_b_2719_ = v___x_2742_;
goto _start;
}
}
}
else
{
lean_object* v_a_2747_; lean_object* v___x_2749_; uint8_t v_isShared_2750_; uint8_t v_isSharedCheck_2764_; 
v_a_2747_ = lean_ctor_get(v___x_2735_, 0);
v_isSharedCheck_2764_ = !lean_is_exclusive(v___x_2735_);
if (v_isSharedCheck_2764_ == 0)
{
v___x_2749_ = v___x_2735_;
v_isShared_2750_ = v_isSharedCheck_2764_;
goto v_resetjp_2748_;
}
else
{
lean_inc(v_a_2747_);
lean_dec(v___x_2735_);
v___x_2749_ = lean_box(0);
v_isShared_2750_ = v_isSharedCheck_2764_;
goto v_resetjp_2748_;
}
v_resetjp_2748_:
{
uint8_t v___x_2751_; 
v___x_2751_ = l_Lean_Exception_isInterrupt(v_a_2747_);
if (v___x_2751_ == 0)
{
uint8_t v___x_2752_; 
lean_inc(v_a_2747_);
v___x_2752_ = l_Lean_Exception_isRuntime(v_a_2747_);
if (v___x_2752_ == 0)
{
lean_object* v___y_2753_; uint8_t v___y_2754_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_2732_, v___x_2752_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_);
v___y_2753_ = _res.v0;
v___y_2754_ = _res.v1;
}
if (v___y_2754_ == 0)
{
lean_object* v___x_2756_; 
lean_dec(v___y_2753_);
if (v_isShared_2750_ == 0)
{
lean_ctor_set_tag(v___x_2749_, 0);
v___x_2756_ = v___x_2749_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v_a_2747_);
v___x_2756_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
lean_object* v___x_2757_; 
v___x_2757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2757_, 0, v___x_2756_);
lean_ctor_set(v___x_2757_, 1, v_b_2719_);
v_as_x27_2718_ = v_tail_2731_;
v_b_2719_ = v___x_2757_;
goto _start;
}
}
else
{
uint8_t v_tag_2761_; 
lean_del_object(v___x_2749_);
lean_dec(v_a_2747_);
lean_dec(v_b_2719_);
v_tag_2761_ = 1;
struct lean_results_1 _res = {v___y_2753_, v_tag_2761_};
return _res;
}
}
else
{
uint8_t v_tag_2762_; 
lean_del_object(v___x_2749_);
lean_dec(v___y_2732_);
lean_dec(v_b_2719_);
v_tag_2762_ = 1;
struct lean_results_1 _res = {v_a_2747_, v_tag_2762_};
return _res;
}
}
else
{
uint8_t v_tag_2763_; 
lean_del_object(v___x_2749_);
lean_dec(v___y_2732_);
lean_dec(v_b_2719_);
v_tag_2763_ = 1;
struct lean_results_1 _res = {v_a_2747_, v_tag_2763_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2765_; 
lean_dec(v_b_2719_);
v_tag_2765_ = 1;
struct lean_results_1 _res = {v___y_2732_, v_tag_2765_};
return _res;
}
}
else
{
uint8_t v_tag_2729_; 
v_tag_2729_ = 0;
struct lean_results_1 _res = {v_b_2719_, v_tag_2729_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg___boxed(lean_object* v_as_x27_2766_, lean_object* v_b_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_){
_start:
{
lean_object* v_res_2777_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg(v_as_x27_2766_, v_b_2767_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_);
v_res_2777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2777_, 0, _res.v0);
}
lean_dec(v___y_2775_);
lean_dec_ref(v___y_2774_);
lean_dec(v___y_2773_);
lean_dec_ref(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2770_);
lean_dec(v___y_2769_);
lean_dec_ref(v___y_2768_);
lean_dec(v_as_x27_2766_);
return v_res_2777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par_x27___redArg(lean_object* v_jobs_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_){
_start:
{
lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___y_2790_; uint8_t v___y_2791_; 
v___x_2788_ = lean_st_ref_get(v_a_2780_);
v___x_2789_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg(v_jobs_2778_, v___x_2789_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_);
v___y_2790_ = _res.v0;
v___y_2791_ = _res.v1;
}
if (v___y_2791_ == 0)
{
lean_object* v___y_2792_; uint8_t v___y_2793_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg(v___y_2790_, v___x_2789_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_);
v___y_2792_ = _res.v0;
v___y_2793_ = _res.v1;
}
lean_dec(v___y_2790_);
if (v___y_2793_ == 0)
{
lean_object* v___x_2794_; lean_object* v___x_2795_; uint8_t v_tag_2796_; 
v___x_2794_ = lean_st_ref_swap(v_a_2780_, v___x_2788_);
lean_dec(v___x_2794_);
v___x_2795_ = l_List_reverse___redArg(v___y_2792_);
v_tag_2796_ = 0;
struct lean_results_1 _res = {v___x_2795_, v_tag_2796_};
return _res;
}
else
{
lean_dec(v___x_2788_);
struct lean_results_1 _res = {v___y_2792_, v___y_2793_};
return _res;
}
}
else
{
uint8_t v_tag_2797_; 
lean_dec(v___x_2788_);
v_tag_2797_ = 1;
struct lean_results_1 _res = {v___y_2790_, v_tag_2797_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par_x27___redArg___boxed(lean_object* v_jobs_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_){
_start:
{
lean_object* v_res_2808_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_par_x27___redArg(v_jobs_2798_, v_a_2799_, v_a_2800_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_);
v_res_2808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2808_, 0, _res.v0);
}
lean_dec(v_a_2806_);
lean_dec_ref(v_a_2805_);
lean_dec(v_a_2804_);
lean_dec_ref(v_a_2803_);
lean_dec(v_a_2802_);
lean_dec_ref(v_a_2801_);
lean_dec(v_a_2800_);
lean_dec_ref(v_a_2799_);
return v_res_2808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_par_x27(lean_object* v_00_u03b1_2809_, lean_object* v_jobs_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_par_x27___redArg(v_jobs_2810_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_par_x27___boxed(lean_object* v_00_u03b1_2822_, lean_object* v_jobs_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_){
_start:
{
lean_object* v_res_2833_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_par_x27(v_00_u03b1_2822_, v_jobs_2823_, v_a_2824_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_);
v_res_2833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2833_, 0, _res.v0);
}
lean_dec(v_a_2831_);
lean_dec_ref(v_a_2830_);
lean_dec(v_a_2829_);
lean_dec_ref(v_a_2828_);
lean_dec(v_a_2827_);
lean_dec_ref(v_a_2826_);
lean_dec(v_a_2825_);
lean_dec_ref(v_a_2824_);
return v_res_2833_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0(lean_object* v_00_u03b1_2834_, lean_object* v_as_2835_, lean_object* v_as_x27_2836_, lean_object* v_b_2837_, lean_object* v_a_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg(v_as_x27_2836_, v_b_2837_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___boxed(lean_object* v_00_u03b1_2850_, lean_object* v_as_2851_, lean_object* v_as_x27_2852_, lean_object* v_b_2853_, lean_object* v_a_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
lean_object* v_res_2864_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0(v_00_u03b1_2850_, v_as_2851_, v_as_x27_2852_, v_b_2853_, v_a_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_);
v_res_2864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2864_, 0, _res.v0);
}
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec_ref(v___y_2857_);
lean_dec(v___y_2856_);
lean_dec_ref(v___y_2855_);
lean_dec(v_as_x27_2852_);
lean_dec(v_as_2851_);
return v_res_2864_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0(lean_object* v_a_2865_, lean_object* v___x_2866_, lean_object* v_____r_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_){
_start:
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; uint8_t v_tag_2880_; 
v___x_2877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2877_, 0, v_a_2865_);
v___x_2878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
lean_ctor_set(v___x_2878_, 1, v___x_2866_);
v___x_2879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2878_);
v_tag_2880_ = 0;
struct lean_results_1 _res = {v___x_2879_, v_tag_2880_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0___boxed(lean_object* v_a_2881_, lean_object* v___x_2882_, lean_object* v_____r_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_){
_start:
{
lean_object* v_res_2893_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0(v_a_2881_, v___x_2882_, v_____r_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_);
v_res_2893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2893_, 0, _res.v0);
}
lean_dec(v___y_2891_);
lean_dec_ref(v___y_2890_);
lean_dec(v___y_2889_);
lean_dec_ref(v___y_2888_);
lean_dec(v___y_2887_);
lean_dec_ref(v___y_2886_);
lean_dec(v___y_2885_);
lean_dec_ref(v___y_2884_);
return v_res_2893_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg(uint8_t v_cancel_2894_, lean_object* v_fst_2895_, lean_object* v_a_2896_, lean_object* v_b_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_){
_start:
{
if (!lean_is_scalar(v_a_2896_))
{
lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v_fst_2911_; lean_object* v_snd_2912_; lean_object* v___y_2914_; lean_object* v___y_2923_; uint8_t v___y_2924_; 
lean_dec_ref(v_b_2897_);
v___x_2908_ = lean_box(0);
v___x_2909_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
v___x_2910_ = l_IO_waitAny_x27___redArg(v_a_2896_);
v_fst_2911_ = lean_ctor_get(v___x_2910_, 0);
lean_inc(v_fst_2911_);
v_snd_2912_ = lean_ctor_get(v___x_2910_, 1);
lean_inc(v_snd_2912_);
lean_dec_ref(v___x_2910_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_2899_, v___y_2901_, v___y_2903_, v___y_2905_);
v___y_2923_ = _res.v0;
v___y_2924_ = _res.v1;
}
if (v___y_2924_ == 0)
{
lean_object* v___x_2925_; 
lean_inc(v___y_2905_);
lean_inc_ref(v___y_2904_);
lean_inc(v___y_2903_);
lean_inc_ref(v___y_2902_);
lean_inc(v___y_2901_);
lean_inc_ref(v___y_2900_);
lean_inc(v___y_2899_);
lean_inc_ref(v___y_2898_);
v___x_2925_ = lean_apply_9(v_fst_2911_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_, lean_box(0));
if (lean_ptr_tag(v___x_2925_) == 0)
{
lean_dec(v___y_2923_);
if (v_cancel_2894_ == 0)
{
lean_object* v_a_2926_; lean_object* v___x_2927_; 
v_a_2926_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_a_2926_);
lean_dec_ref_known(v___x_2925_, 1);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0(v_a_2926_, v___x_2908_, v___x_2908_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v___x_2927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2927_, 0, _res.v0);
}
v___y_2914_ = v___x_2927_;
goto v___jp_2913_;
}
else
{
lean_object* v_a_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
v_a_2928_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_a_2928_);
lean_dec_ref_known(v___x_2925_, 1);
lean_inc_ref(v_fst_2895_);
v___x_2929_ = lean_apply_1(v_fst_2895_, lean_box(0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___lam__0(v_a_2928_, v___x_2908_, v___x_2929_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v___x_2930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2930_, 0, _res.v0);
}
v___y_2914_ = v___x_2930_;
goto v___jp_2913_;
}
}
else
{
lean_object* v_a_2931_; uint8_t v___x_2932_; 
v_a_2931_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_a_2931_);
lean_dec_ref_known(v___x_2925_, 1);
v___x_2932_ = l_Lean_Exception_isInterrupt(v_a_2931_);
if (v___x_2932_ == 0)
{
uint8_t v___x_2933_; 
lean_inc(v_a_2931_);
v___x_2933_ = l_Lean_Exception_isRuntime(v_a_2931_);
if (v___x_2933_ == 0)
{
lean_object* v___y_2934_; uint8_t v___y_2935_; 
lean_dec(v_a_2931_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_2923_, v___x_2933_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v___y_2934_ = _res.v0;
v___y_2935_ = _res.v1;
}
if (v___y_2935_ == 0)
{
lean_dec(v___y_2934_);
v_a_2896_ = v_snd_2912_;
v_b_2897_ = v___x_2909_;
goto _start;
}
else
{
uint8_t v_tag_2938_; 
lean_dec(v_snd_2912_);
lean_dec_ref(v_fst_2895_);
v_tag_2938_ = 1;
struct lean_results_1 _res = {v___y_2934_, v_tag_2938_};
return _res;
}
}
else
{
uint8_t v_tag_2939_; 
lean_dec(v___y_2923_);
lean_dec(v_snd_2912_);
lean_dec_ref(v_fst_2895_);
v_tag_2939_ = 1;
struct lean_results_1 _res = {v_a_2931_, v_tag_2939_};
return _res;
}
}
else
{
uint8_t v_tag_2940_; 
lean_dec(v___y_2923_);
lean_dec(v_snd_2912_);
lean_dec_ref(v_fst_2895_);
v_tag_2940_ = 1;
struct lean_results_1 _res = {v_a_2931_, v_tag_2940_};
return _res;
}
}
}
else
{
uint8_t v_tag_2941_; 
lean_dec(v_snd_2912_);
lean_dec(v_fst_2911_);
lean_dec_ref(v_fst_2895_);
v_tag_2941_ = 1;
struct lean_results_1 _res = {v___y_2923_, v_tag_2941_};
return _res;
}
v___jp_2913_:
{
if (lean_ptr_tag(v___y_2914_) == 0)
{
lean_object* v_a_2915_; 
v_a_2915_ = lean_ctor_get(v___y_2914_, 0);
lean_inc(v_a_2915_);
lean_dec_ref_known(v___y_2914_, 1);
if (lean_obj_tag(v_a_2915_) == 0)
{
lean_object* v_a_2916_; uint8_t v_tag_2917_; 
lean_dec(v_snd_2912_);
lean_dec_ref(v_fst_2895_);
v_a_2916_ = lean_ctor_get(v_a_2915_, 0);
lean_inc(v_a_2916_);
lean_dec_ref_known(v_a_2915_, 1);
v_tag_2917_ = 0;
struct lean_results_1 _res = {v_a_2916_, v_tag_2917_};
return _res;
}
else
{
lean_object* v_a_2918_; 
v_a_2918_ = lean_ctor_get(v_a_2915_, 0);
lean_inc(v_a_2918_);
lean_dec_ref_known(v_a_2915_, 1);
v_a_2896_ = v_snd_2912_;
v_b_2897_ = v_a_2918_;
goto _start;
}
}
else
{
lean_object* v_a_2921_; uint8_t v_tag_2922_; 
lean_dec(v_snd_2912_);
lean_dec_ref(v_fst_2895_);
v_a_2921_ = lean_ctor_get(v___y_2914_, 0);
lean_inc(v_a_2921_);
lean_dec_ref_known(v___y_2914_, 1);
v_tag_2922_ = 1;
struct lean_results_1 _res = {v_a_2921_, v_tag_2922_};
return _res;
}
}
}
else
{
uint8_t v_tag_2907_; 
lean_dec_ref(v_fst_2895_);
v_tag_2907_ = 0;
struct lean_results_1 _res = {v_b_2897_, v_tag_2907_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg___boxed(lean_object* v_cancel_2942_, lean_object* v_fst_2943_, lean_object* v_a_2944_, lean_object* v_b_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
uint8_t v_cancel_boxed_2955_; lean_object* v_res_2956_; 
v_cancel_boxed_2955_ = lean_unbox(v_cancel_2942_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg(v_cancel_boxed_2955_, v_fst_2943_, v_a_2944_, v_b_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_, v___y_2953_);
v_res_2956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2956_, 0, _res.v0);
}
lean_dec(v___y_2953_);
lean_dec_ref(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec_ref(v___y_2950_);
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
return v_res_2956_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg(lean_object* v_msg_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_){
_start:
{
lean_object* v_ref_2963_; lean_object* v___y_2964_; uint8_t v___y_2965_; lean_object* v___x_2966_; uint8_t v_tag_2967_; 
v_ref_2963_ = lean_ctor_get(v___y_2960_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1_spec__1(v_msg_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_);
v___y_2964_ = _res.v0;
v___y_2965_ = _res.v1;
}
lean_inc(v_ref_2963_);
v___x_2966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2966_, 0, v_ref_2963_);
lean_ctor_set(v___x_2966_, 1, v___y_2964_);
v_tag_2967_ = 1;
struct lean_results_1 _res = {v___x_2966_, v_tag_2967_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg___boxed(lean_object* v_msg_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_){
_start:
{
lean_object* v_res_2974_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg(v_msg_2968_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_);
v_res_2974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2974_, 0, _res.v0);
}
lean_dec(v___y_2972_);
lean_dec_ref(v___y_2971_);
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
return v_res_2974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parFirst___redArg(lean_object* v_jobs_2975_, uint8_t v_cancel_2976_, lean_object* v_a_2977_, lean_object* v_a_2978_, lean_object* v_a_2979_, lean_object* v_a_2980_, lean_object* v_a_2981_, lean_object* v_a_2982_, lean_object* v_a_2983_, lean_object* v_a_2984_){
_start:
{
lean_object* v___y_2986_; uint8_t v___y_2987_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg(v_jobs_2975_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_, v_a_2981_, v_a_2982_, v_a_2983_, v_a_2984_);
v___y_2986_ = _res.v0;
v___y_2987_ = _res.v1;
}
if (v___y_2987_ == 0)
{
lean_object* v_fst_2988_; lean_object* v_snd_2989_; lean_object* v___x_2990_; lean_object* v___y_2991_; uint8_t v___y_2992_; 
v_fst_2988_ = lean_ctor_get(v___y_2986_, 0);
lean_inc(v_fst_2988_);
v_snd_2989_ = lean_ctor_get(v___y_2986_, 1);
lean_inc(v_snd_2989_);
lean_dec(v___y_2986_);
v___x_2990_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg(v_cancel_2976_, v_fst_2988_, v_snd_2989_, v___x_2990_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_, v_a_2981_, v_a_2982_, v_a_2983_, v_a_2984_);
v___y_2991_ = _res.v0;
v___y_2992_ = _res.v1;
}
if (v___y_2992_ == 0)
{
lean_object* v_fst_2993_; 
v_fst_2993_ = lean_ctor_get(v___y_2991_, 0);
lean_inc(v_fst_2993_);
lean_dec(v___y_2991_);
if (!lean_is_scalar(v_fst_2993_))
{
lean_object* v_val_2997_; uint8_t v_tag_2998_; 
v_val_2997_ = lean_ctor_get(v_fst_2993_, 0);
lean_inc(v_val_2997_);
lean_dec_ref_known(v_fst_2993_, 1);
v_tag_2998_ = 0;
struct lean_results_1 _res = {v_val_2997_, v_tag_2998_};
return _res;
}
else
{
lean_object* v___x_2994_; 
v___x_2994_ = lean_obj_once(&l_Lean_Core_CoreM_parFirst___redArg___closed__1, &l_Lean_Core_CoreM_parFirst___redArg___closed__1_once, _init_l_Lean_Core_CoreM_parFirst___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg(v___x_2994_, v_a_2981_, v_a_2982_, v_a_2983_, v_a_2984_);
}
}
else
{
uint8_t v_tag_2999_; 
v_tag_2999_ = 1;
struct lean_results_1 _res = {v___y_2991_, v_tag_2999_};
return _res;
}
}
else
{
uint8_t v_tag_3000_; 
v_tag_3000_ = 1;
struct lean_results_1 _res = {v___y_2986_, v_tag_3000_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parFirst___redArg___boxed(lean_object* v_jobs_3001_, lean_object* v_cancel_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_){
_start:
{
uint8_t v_cancel_boxed_3012_; lean_object* v_res_3013_; 
v_cancel_boxed_3012_ = lean_unbox(v_cancel_3002_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parFirst___redArg(v_jobs_3001_, v_cancel_boxed_3012_, v_a_3003_, v_a_3004_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_);
v_res_3013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3013_, 0, _res.v0);
}
lean_dec(v_a_3010_);
lean_dec_ref(v_a_3009_);
lean_dec(v_a_3008_);
lean_dec_ref(v_a_3007_);
lean_dec(v_a_3006_);
lean_dec_ref(v_a_3005_);
lean_dec(v_a_3004_);
lean_dec_ref(v_a_3003_);
return v_res_3013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_TacticM_parFirst(lean_object* v_00_u03b1_3014_, lean_object* v_jobs_3015_, uint8_t v_cancel_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_){
_start:
{
return l_Lean_Elab_Tactic_TacticM_parFirst___redArg(v_jobs_3015_, v_cancel_3016_, v_a_3017_, v_a_3018_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_, v_a_3023_, v_a_3024_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_TacticM_parFirst___boxed(lean_object* v_00_u03b1_3028_, lean_object* v_jobs_3029_, lean_object* v_cancel_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_){
_start:
{
uint8_t v_cancel_boxed_3040_; lean_object* v_res_3041_; 
v_cancel_boxed_3040_ = lean_unbox(v_cancel_3030_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_TacticM_parFirst(v_00_u03b1_3028_, v_jobs_3029_, v_cancel_boxed_3040_, v_a_3031_, v_a_3032_, v_a_3033_, v_a_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_);
v_res_3041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3041_, 0, _res.v0);
}
lean_dec(v_a_3038_);
lean_dec_ref(v_a_3037_);
lean_dec(v_a_3036_);
lean_dec_ref(v_a_3035_);
lean_dec(v_a_3034_);
lean_dec_ref(v_a_3033_);
lean_dec(v_a_3032_);
lean_dec_ref(v_a_3031_);
return v_res_3041_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0(lean_object* v_00_u03b1_3042_, uint8_t v_cancel_3043_, lean_object* v_fst_3044_, lean_object* v_inst_3045_, lean_object* v_R_3046_, lean_object* v_a_3047_, lean_object* v_b_3048_, lean_object* v_c_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg(v_cancel_3043_, v_fst_3044_, v_a_3047_, v_b_3048_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_3061_ = _args[0];
lean_object* v_cancel_3062_ = _args[1];
lean_object* v_fst_3063_ = _args[2];
lean_object* v_inst_3064_ = _args[3];
lean_object* v_R_3065_ = _args[4];
lean_object* v_a_3066_ = _args[5];
lean_object* v_b_3067_ = _args[6];
lean_object* v_c_3068_ = _args[7];
lean_object* v___y_3069_ = _args[8];
lean_object* v___y_3070_ = _args[9];
lean_object* v___y_3071_ = _args[10];
lean_object* v___y_3072_ = _args[11];
lean_object* v___y_3073_ = _args[12];
lean_object* v___y_3074_ = _args[13];
lean_object* v___y_3075_ = _args[14];
lean_object* v___y_3076_ = _args[15];
lean_object* v___y_3077_ = _args[16];
_start:
{
uint8_t v_cancel_boxed_3078_; lean_object* v_res_3079_; 
v_cancel_boxed_3078_ = lean_unbox(v_cancel_3062_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0(v_00_u03b1_3061_, v_cancel_boxed_3078_, v_fst_3063_, v_inst_3064_, v_R_3065_, v_a_3066_, v_b_3067_, v_c_3068_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_);
v_res_3079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3079_, 0, _res.v0);
}
lean_dec(v___y_3076_);
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec(v___y_3072_);
lean_dec_ref(v___y_3071_);
lean_dec(v___y_3070_);
lean_dec_ref(v___y_3069_);
return v_res_3079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1(lean_object* v_00_u03b1_3080_, lean_object* v_msg_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___redArg(v_msg_3081_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1___boxed(lean_object* v_00_u03b1_3093_, lean_object* v_msg_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_){
_start:
{
lean_object* v_res_3104_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1(v_00_u03b1_3093_, v_msg_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_, v___y_3102_);
v_res_3104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3104_, 0, _res.v0);
}
lean_dec(v___y_3102_);
lean_dec_ref(v___y_3101_);
lean_dec(v___y_3100_);
lean_dec_ref(v___y_3099_);
lean_dec(v___y_3098_);
lean_dec_ref(v___y_3097_);
lean_dec(v___y_3096_);
lean_dec_ref(v___y_3095_);
return v_res_3104_;
}
}
lean_object* runtime_initialize_Lean_Elab_Task(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Parallel(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Task(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Parallel(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Task(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Parallel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Task(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Parallel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Parallel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Parallel(builtin);
}
#ifdef __cplusplus
}
#endif
