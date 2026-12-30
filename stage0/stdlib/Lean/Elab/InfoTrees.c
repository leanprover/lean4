// Lean compiler output
// Module: Lean.Elab.InfoTrees
// Imports: public import Lean.Elab.Command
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_InfoTree_format(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_io_error_to_string(lean_object*);
size_t lean_array_size(lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoState_substituteLazy(lean_object*);
lean_object* lean_task_get_own(lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1_spec__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "infoTreesCmd"};
static const lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__1_value),LEAN_SCALAR_PTR_LITERAL(247, 96, 116, 19, 43, 63, 104, 107)}};
static const lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Info trees are disabled, can not use `#info_trees`."};
static const lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__3_value)}};
static const lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__4_value)}};
static const lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "InfoTrees"};
static const lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "elabInfoTrees"};
static const lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(145, 196, 130, 195, 127, 154, 35, 89)}};
static const lean_ctor_object l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value_aux_3),((lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(211, 70, 3, 71, 156, 165, 10, 229)}};
static const lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_3_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg(){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___closed__0);
v_tag_6_ = 1;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg___boxed(lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0(lean_object* v_00_u03b1_9_, lean_object* v___y_10_, lean_object* v___y_11_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___boxed(lean_object* v_00_u03b1_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0(v_00_u03b1_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_19_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__5(lean_object* v_opts_20_, lean_object* v_opt_21_){
_start:
{
lean_object* v_name_22_; lean_object* v_defValue_23_; lean_object* v_map_24_; lean_object* v___x_25_; 
v_name_22_ = lean_ctor_get(v_opt_21_, 0);
v_defValue_23_ = lean_ctor_get(v_opt_21_, 1);
v_map_24_ = lean_ctor_get(v_opts_20_, 0);
v___x_25_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_24_, v_name_22_);
if (!lean_is_scalar(v___x_25_))
{
lean_object* v_val_27_; 
v_val_27_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_val_27_);
lean_dec_ref_known(v___x_25_, 1);
if (lean_obj_tag(v_val_27_) == 1)
{
uint8_t v_v_28_; 
v_v_28_ = lean_ctor_get_uint8(v_val_27_, 0);
lean_dec_ref_known(v_val_27_, 0);
return v_v_28_;
}
else
{
uint8_t v___x_29_; 
lean_dec(v_val_27_);
v___x_29_ = lean_unbox(v_defValue_23_);
return v___x_29_;
}
}
else
{
uint8_t v___x_26_; 
v___x_26_ = lean_unbox(v_defValue_23_);
return v___x_26_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__5___boxed(lean_object* v_opts_30_, lean_object* v_opt_31_){
_start:
{
uint8_t v_res_32_; lean_object* v_r_33_; 
v_res_32_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__5(v_opts_30_, v_opt_31_);
lean_dec_ref(v_opt_31_);
lean_dec_ref(v_opts_30_);
v_r_33_ = lean_box(v_res_32_);
return v_r_33_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_34_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__0);
v___x_36_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
return v___x_36_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_37_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_38_ = lean_unsigned_to_nat(0u);
v___x_39_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
lean_ctor_set(v___x_39_, 2, v___x_38_);
lean_ctor_set(v___x_39_, 3, v___x_38_);
lean_ctor_set(v___x_39_, 4, v___x_37_);
lean_ctor_set(v___x_39_, 5, v___x_37_);
lean_ctor_set(v___x_39_, 6, v___x_37_);
lean_ctor_set(v___x_39_, 7, v___x_37_);
lean_ctor_set(v___x_39_, 8, v___x_37_);
lean_ctor_set(v___x_39_, 9, v___x_37_);
lean_ctor_set(v___x_39_, 10, v___x_37_);
return v___x_39_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = lean_unsigned_to_nat(32u);
v___x_41_ = lean_mk_empty_array_with_capacity(v___x_40_);
v___x_42_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
return v___x_42_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_43_ = ((size_t)5ULL);
v___x_44_ = lean_unsigned_to_nat(0u);
v___x_45_ = lean_unsigned_to_nat(32u);
v___x_46_ = lean_mk_empty_array_with_capacity(v___x_45_);
v___x_47_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__3);
v___x_48_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_48_, 0, v___x_47_);
lean_ctor_set(v___x_48_, 1, v___x_46_);
lean_ctor_set(v___x_48_, 2, v___x_44_);
lean_ctor_set(v___x_48_, 3, v___x_44_);
lean_ctor_set_usize(v___x_48_, 4, v___x_43_);
return v___x_48_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_49_ = lean_box(1);
v___x_50_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__4);
v___x_51_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_52_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set(v___x_52_, 1, v___x_50_);
lean_ctor_set(v___x_52_, 2, v___x_49_);
return v___x_52_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg(lean_object* v_msgData_53_, lean_object* v___y_54_){
_start:
{
lean_object* v___x_56_; lean_object* v_env_57_; uint8_t v___x_58_; lean_object* v_env_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v_scopes_62_; lean_object* v___x_63_; lean_object* v_opts_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v_tag_69_; 
v___x_56_ = lean_st_ref_get(v___y_54_);
v_env_57_ = lean_ctor_get(v___x_56_, 0);
lean_inc_ref(v_env_57_);
lean_dec(v___x_56_);
v___x_58_ = 0;
v_env_59_ = l_Lean_Environment_setRecordingDeps(v_env_57_, v___x_58_);
v___x_60_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_61_ = lean_st_ref_get(v___y_54_);
v_scopes_62_ = lean_ctor_get(v___x_61_, 2);
lean_inc(v_scopes_62_);
lean_dec(v___x_61_);
v___x_63_ = l_List_head_x21___redArg(v___x_60_, v_scopes_62_);
lean_dec(v_scopes_62_);
v_opts_64_ = lean_ctor_get(v___x_63_, 1);
lean_inc_ref(v_opts_64_);
lean_dec(v___x_63_);
v___x_65_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__2);
v___x_66_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___closed__5);
v___x_67_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_67_, 0, v_env_59_);
lean_ctor_set(v___x_67_, 1, v___x_65_);
lean_ctor_set(v___x_67_, 2, v___x_66_);
lean_ctor_set(v___x_67_, 3, v_opts_64_);
v___x_68_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_68_, 0, v___x_67_);
lean_ctor_set(v___x_68_, 1, v_msgData_53_);
v_tag_69_ = 0;
struct lean_results_1 _res = {v___x_68_, v_tag_69_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msgData_70_, lean_object* v___y_71_, lean_object* v___y_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg(v_msgData_70_, v___y_71_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v___y_71_);
return v_res_73_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0(uint8_t v_suppressElabErrors_75_, lean_object* v_x_76_){
_start:
{
if (lean_obj_tag(v_x_76_) == 1)
{
lean_object* v_pre_77_; 
v_pre_77_ = lean_ctor_get(v_x_76_, 0);
if (lean_obj_tag(v_pre_77_) == 0)
{
lean_object* v_str_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v_str_78_ = lean_ctor_get(v_x_76_, 1);
v___x_79_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___closed__0));
v___x_80_ = lean_string_dec_eq(v_str_78_, v___x_79_);
if (v___x_80_ == 0)
{
return v___x_80_;
}
else
{
return v_suppressElabErrors_75_;
}
}
else
{
uint8_t v___x_81_; 
v___x_81_ = 0;
return v___x_81_;
}
}
else
{
uint8_t v___x_82_; 
v___x_82_ = 0;
return v___x_82_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___boxed(lean_object* v_suppressElabErrors_83_, lean_object* v_x_84_){
_start:
{
uint8_t v_suppressElabErrors_boxed_85_; uint8_t v_res_86_; lean_object* v_r_87_; 
v_suppressElabErrors_boxed_85_ = lean_unbox(v_suppressElabErrors_83_);
v_res_86_ = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0(v_suppressElabErrors_boxed_85_, v_x_84_);
lean_dec(v_x_84_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3(lean_object* v_ref_89_, lean_object* v_msgData_90_, uint8_t v_severity_91_, uint8_t v_isSilent_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
uint8_t v___y_97_; lean_object* v___y_98_; lean_object* v___y_99_; lean_object* v___y_100_; lean_object* v___y_101_; lean_object* v___y_102_; uint8_t v___y_103_; lean_object* v___y_104_; uint8_t v___y_142_; lean_object* v___y_143_; uint8_t v___y_144_; lean_object* v___y_145_; uint8_t v___y_162_; lean_object* v___y_163_; uint8_t v___y_164_; lean_object* v___y_165_; uint8_t v___y_169_; uint8_t v___y_170_; uint8_t v___x_178_; uint8_t v___y_180_; uint8_t v___x_190_; 
v___x_178_ = 2;
v___x_190_ = l_Lean_instBEqMessageSeverity_beq(v_severity_91_, v___x_178_);
if (v___x_190_ == 0)
{
v___y_180_ = v___x_190_;
goto v___jp_179_;
}
else
{
uint8_t v___x_191_; 
lean_inc_ref(v_msgData_90_);
v___x_191_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_90_);
if (v___x_191_ == 0)
{
v___y_180_ = v___x_191_;
goto v___jp_179_;
}
else
{
lean_object* v___x_192_; uint8_t v_tag_193_; 
lean_dec_ref(v_msgData_90_);
v___x_192_ = lean_box(0);
v_tag_193_ = 0;
struct lean_results_1 _res = {v___x_192_, v_tag_193_};
return _res;
}
}
v___jp_96_:
{
lean_object* v___y_105_; uint8_t v___y_106_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_104_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
if (v___y_106_ == 0)
{
lean_object* v_currNamespace_107_; lean_object* v___y_108_; uint8_t v___y_109_; 
v_currNamespace_107_ = lean_ctor_get(v___y_105_, 2);
lean_inc(v_currNamespace_107_);
lean_dec(v___y_105_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_104_);
v___y_108_ = _res.v0;
v___y_109_ = _res.v1;
}
if (v___y_109_ == 0)
{
lean_object* v_openDecls_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v_env_115_; lean_object* v_messages_116_; lean_object* v_scopes_117_; lean_object* v_usedQuotCtxts_118_; lean_object* v_nextMacroScope_119_; lean_object* v_maxRecDepth_120_; lean_object* v_ngen_121_; lean_object* v_auxDeclNGen_122_; lean_object* v_infoState_123_; lean_object* v_traceState_124_; lean_object* v_snapshotTasks_125_; lean_object* v_prevLinterStates_126_; lean_object* v_codeQualityEntryTasks_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_138_; 
v_openDecls_110_ = lean_ctor_get(v___y_108_, 3);
lean_inc(v_openDecls_110_);
lean_dec(v___y_108_);
v___x_111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_111_, 0, v_currNamespace_107_);
lean_ctor_set(v___x_111_, 1, v_openDecls_110_);
v___x_112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
lean_ctor_set(v___x_112_, 1, v___y_101_);
lean_inc_ref(v___y_99_);
lean_inc_ref(v___y_102_);
v___x_113_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_113_, 0, v___y_102_);
lean_ctor_set(v___x_113_, 1, v___y_100_);
lean_ctor_set(v___x_113_, 2, v___y_98_);
lean_ctor_set(v___x_113_, 3, v___y_99_);
lean_ctor_set(v___x_113_, 4, v___x_112_);
lean_ctor_set_uint8(v___x_113_, sizeof(void*)*5, v___y_97_);
lean_ctor_set_uint8(v___x_113_, sizeof(void*)*5 + 1, v___y_103_);
lean_ctor_set_uint8(v___x_113_, sizeof(void*)*5 + 2, v_isSilent_92_);
v___x_114_ = lean_st_ref_take(v___y_104_);
v_env_115_ = lean_ctor_get(v___x_114_, 0);
v_messages_116_ = lean_ctor_get(v___x_114_, 1);
v_scopes_117_ = lean_ctor_get(v___x_114_, 2);
v_usedQuotCtxts_118_ = lean_ctor_get(v___x_114_, 3);
v_nextMacroScope_119_ = lean_ctor_get(v___x_114_, 4);
v_maxRecDepth_120_ = lean_ctor_get(v___x_114_, 5);
v_ngen_121_ = lean_ctor_get(v___x_114_, 6);
v_auxDeclNGen_122_ = lean_ctor_get(v___x_114_, 7);
v_infoState_123_ = lean_ctor_get(v___x_114_, 8);
v_traceState_124_ = lean_ctor_get(v___x_114_, 9);
v_snapshotTasks_125_ = lean_ctor_get(v___x_114_, 10);
v_prevLinterStates_126_ = lean_ctor_get(v___x_114_, 11);
v_codeQualityEntryTasks_127_ = lean_ctor_get(v___x_114_, 12);
v_isSharedCheck_138_ = !lean_is_exclusive(v___x_114_);
if (v_isSharedCheck_138_ == 0)
{
v___x_129_ = v___x_114_;
v_isShared_130_ = v_isSharedCheck_138_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_codeQualityEntryTasks_127_);
lean_inc(v_prevLinterStates_126_);
lean_inc(v_snapshotTasks_125_);
lean_inc(v_traceState_124_);
lean_inc(v_infoState_123_);
lean_inc(v_auxDeclNGen_122_);
lean_inc(v_ngen_121_);
lean_inc(v_maxRecDepth_120_);
lean_inc(v_nextMacroScope_119_);
lean_inc(v_usedQuotCtxts_118_);
lean_inc(v_scopes_117_);
lean_inc(v_messages_116_);
lean_inc(v_env_115_);
lean_dec(v___x_114_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_138_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_131_ = lean_box(0);
v___x_132_ = l_Lean_MessageLog_add(v___x_113_, v_messages_116_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 1, v___x_132_);
v___x_134_ = v___x_129_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v_env_115_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v___x_132_);
lean_ctor_set(v_reuseFailAlloc_137_, 2, v_scopes_117_);
lean_ctor_set(v_reuseFailAlloc_137_, 3, v_usedQuotCtxts_118_);
lean_ctor_set(v_reuseFailAlloc_137_, 4, v_nextMacroScope_119_);
lean_ctor_set(v_reuseFailAlloc_137_, 5, v_maxRecDepth_120_);
lean_ctor_set(v_reuseFailAlloc_137_, 6, v_ngen_121_);
lean_ctor_set(v_reuseFailAlloc_137_, 7, v_auxDeclNGen_122_);
lean_ctor_set(v_reuseFailAlloc_137_, 8, v_infoState_123_);
lean_ctor_set(v_reuseFailAlloc_137_, 9, v_traceState_124_);
lean_ctor_set(v_reuseFailAlloc_137_, 10, v_snapshotTasks_125_);
lean_ctor_set(v_reuseFailAlloc_137_, 11, v_prevLinterStates_126_);
lean_ctor_set(v_reuseFailAlloc_137_, 12, v_codeQualityEntryTasks_127_);
v___x_134_ = v_reuseFailAlloc_137_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_135_; uint8_t v_tag_136_; 
v___x_135_ = lean_st_ref_put(v___y_104_, v___x_134_);
v_tag_136_ = 0;
struct lean_results_1 _res = {v___x_131_, v_tag_136_};
return _res;
}
}
}
else
{
uint8_t v_tag_139_; 
lean_dec(v_currNamespace_107_);
lean_dec_ref(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_98_);
v_tag_139_ = 1;
struct lean_results_1 _res = {v___y_108_, v_tag_139_};
return _res;
}
}
else
{
uint8_t v_tag_140_; 
lean_dec_ref(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_98_);
v_tag_140_ = 1;
struct lean_results_1 _res = {v___y_105_, v_tag_140_};
return _res;
}
}
v___jp_141_:
{
lean_object* v_fileName_146_; lean_object* v_fileMap_147_; uint8_t v_suppressElabErrors_148_; lean_object* v___x_149_; lean_object* v___f_150_; lean_object* v___x_151_; lean_object* v___y_152_; uint8_t v___y_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v_fileName_146_ = lean_ctor_get(v___y_93_, 0);
v_fileMap_147_ = lean_ctor_get(v___y_93_, 1);
v_suppressElabErrors_148_ = lean_ctor_get_uint8(v___y_93_, sizeof(void*)*10);
v___x_149_ = lean_box(v_suppressElabErrors_148_);
v___f_150_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_150_, 0, v___x_149_);
v___x_151_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_90_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg(v___x_151_, v___y_94_);
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_147_, 2);
v___x_154_ = l_Lean_FileMap_toPosition(v_fileMap_147_, v___y_143_);
lean_dec(v___y_143_);
v___x_155_ = l_Lean_FileMap_toPosition(v_fileMap_147_, v___y_145_);
lean_dec(v___y_145_);
v___x_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
v___x_157_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___closed__0));
if (v_suppressElabErrors_148_ == 0)
{
lean_dec_ref(v___f_150_);
v___y_97_ = v___y_142_;
v___y_98_ = v___x_156_;
v___y_99_ = v___x_157_;
v___y_100_ = v___x_154_;
v___y_101_ = v___y_152_;
v___y_102_ = v_fileName_146_;
v___y_103_ = v___y_144_;
v___y_104_ = v___y_94_;
goto v___jp_96_;
}
else
{
uint8_t v___x_158_; 
lean_inc(v___y_152_);
v___x_158_ = l_Lean_MessageData_hasTag(v___f_150_, v___y_152_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; uint8_t v_tag_160_; 
lean_dec_ref_known(v___x_156_, 1);
lean_dec_ref(v___x_154_);
lean_dec(v___y_152_);
v___x_159_ = lean_box(0);
v_tag_160_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_160_};
return _res;
}
else
{
v___y_97_ = v___y_142_;
v___y_98_ = v___x_156_;
v___y_99_ = v___x_157_;
v___y_100_ = v___x_154_;
v___y_101_ = v___y_152_;
v___y_102_ = v_fileName_146_;
v___y_103_ = v___y_144_;
v___y_104_ = v___y_94_;
goto v___jp_96_;
}
}
}
v___jp_161_:
{
lean_object* v___x_166_; 
v___x_166_ = l_Lean_Syntax_getTailPos_x3f(v___y_163_, v___y_162_);
lean_dec(v___y_163_);
if (!lean_is_scalar(v___x_166_))
{
lean_object* v_val_167_; 
v_val_167_ = lean_ctor_get(v___x_166_, 0);
lean_inc(v_val_167_);
lean_dec_ref_known(v___x_166_, 1);
v___y_142_ = v___y_162_;
v___y_143_ = v___y_165_;
v___y_144_ = v___y_164_;
v___y_145_ = v_val_167_;
goto v___jp_141_;
}
else
{
lean_inc(v___y_165_);
v___y_142_ = v___y_162_;
v___y_143_ = v___y_165_;
v___y_144_ = v___y_164_;
v___y_145_ = v___y_165_;
goto v___jp_141_;
}
}
v___jp_168_:
{
lean_object* v___y_171_; uint8_t v___y_172_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_93_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
if (v___y_172_ == 0)
{
lean_object* v_ref_173_; lean_object* v___x_174_; 
v_ref_173_ = l_Lean_replaceRef(v_ref_89_, v___y_171_);
lean_dec(v___y_171_);
v___x_174_ = l_Lean_Syntax_getPos_x3f(v_ref_173_, v___y_169_);
if (!lean_is_scalar(v___x_174_))
{
lean_object* v_val_176_; 
v_val_176_ = lean_ctor_get(v___x_174_, 0);
lean_inc(v_val_176_);
lean_dec_ref_known(v___x_174_, 1);
v___y_162_ = v___y_169_;
v___y_163_ = v_ref_173_;
v___y_164_ = v___y_170_;
v___y_165_ = v_val_176_;
goto v___jp_161_;
}
else
{
lean_object* v___x_175_; 
v___x_175_ = lean_unsigned_to_nat(0u);
v___y_162_ = v___y_169_;
v___y_163_ = v_ref_173_;
v___y_164_ = v___y_170_;
v___y_165_ = v___x_175_;
goto v___jp_161_;
}
}
else
{
uint8_t v_tag_177_; 
lean_dec_ref(v_msgData_90_);
v_tag_177_ = 1;
struct lean_results_1 _res = {v___y_171_, v_tag_177_};
return _res;
}
}
v___jp_179_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v_scopes_183_; lean_object* v___x_184_; lean_object* v_opts_185_; uint8_t v___x_186_; uint8_t v___x_187_; 
v___x_181_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_182_ = lean_st_ref_get(v___y_94_);
v_scopes_183_ = lean_ctor_get(v___x_182_, 2);
lean_inc(v_scopes_183_);
lean_dec(v___x_182_);
v___x_184_ = l_List_head_x21___redArg(v___x_181_, v_scopes_183_);
lean_dec(v_scopes_183_);
v_opts_185_ = lean_ctor_get(v___x_184_, 1);
lean_inc_ref(v_opts_185_);
lean_dec(v___x_184_);
v___x_186_ = 1;
v___x_187_ = l_Lean_instBEqMessageSeverity_beq(v_severity_91_, v___x_186_);
if (v___x_187_ == 0)
{
lean_dec_ref(v_opts_185_);
v___y_169_ = v___y_180_;
v___y_170_ = v_severity_91_;
goto v___jp_168_;
}
else
{
lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_188_ = l_Lean_warningAsError;
v___x_189_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__5(v_opts_185_, v___x_188_);
lean_dec_ref(v_opts_185_);
if (v___x_189_ == 0)
{
v___y_169_ = v___y_180_;
v___y_170_ = v_severity_91_;
goto v___jp_168_;
}
else
{
v___y_169_ = v___y_180_;
v___y_170_ = v___x_178_;
goto v___jp_168_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3___boxed(lean_object* v_ref_194_, lean_object* v_msgData_195_, lean_object* v_severity_196_, lean_object* v_isSilent_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
uint8_t v_severity_boxed_201_; uint8_t v_isSilent_boxed_202_; lean_object* v_res_203_; 
v_severity_boxed_201_ = lean_unbox(v_severity_196_);
v_isSilent_boxed_202_ = lean_unbox(v_isSilent_197_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3(v_ref_194_, v_msgData_195_, v_severity_boxed_201_, v_isSilent_boxed_202_, v___y_198_, v___y_199_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v___y_199_);
lean_dec_ref(v___y_198_);
lean_dec(v_ref_194_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1_spec__1(lean_object* v_msgData_204_, uint8_t v_severity_205_, uint8_t v_isSilent_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v___y_210_; uint8_t v___y_211_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_207_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
lean_object* v___y_212_; uint8_t v___y_213_; 
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3(v___y_210_, v_msgData_204_, v_severity_205_, v_isSilent_206_, v___y_207_, v___y_208_);
v___y_212_ = _res.v0;
v___y_213_ = _res.v1;
}
lean_dec(v___y_210_);
struct lean_results_1 _res = {v___y_212_, v___y_213_};
return _res;
}
else
{
uint8_t v_tag_214_; 
lean_dec_ref(v_msgData_204_);
v_tag_214_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_214_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1_spec__1___boxed(lean_object* v_msgData_215_, lean_object* v_severity_216_, lean_object* v_isSilent_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
uint8_t v_severity_boxed_221_; uint8_t v_isSilent_boxed_222_; lean_object* v_res_223_; 
v_severity_boxed_221_ = lean_unbox(v_severity_216_);
v_isSilent_boxed_222_ = lean_unbox(v_isSilent_217_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1_spec__1(v_msgData_215_, v_severity_boxed_221_, v_isSilent_boxed_222_, v___y_218_, v___y_219_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v___y_219_);
lean_dec_ref(v___y_218_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1(lean_object* v_msgData_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
uint8_t v___x_228_; uint8_t v___x_229_; 
v___x_228_ = 2;
v___x_229_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1_spec__1(v_msgData_224_, v___x_228_, v___x_229_, v___y_225_, v___y_226_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1___boxed(lean_object* v_msgData_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1(v_msgData_232_, v___y_233_, v___y_234_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(lean_object* v_ref_237_, lean_object* v_msgData_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
uint8_t v___x_242_; uint8_t v___x_243_; 
v___x_242_ = 0;
v___x_243_ = 0;
return l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3(v_ref_237_, v_msgData_238_, v___x_242_, v___x_243_, v___y_239_, v___y_240_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2___boxed(lean_object* v_ref_246_, lean_object* v_msgData_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(v_ref_246_, v_msgData_247_, v___y_248_, v___y_249_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v_ref_246_);
return v_res_251_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10(lean_object* v_tk_255_, lean_object* v_as_256_, size_t v_sz_257_, size_t v_i_258_, lean_object* v_b_259_, lean_object* v___y_260_, lean_object* v___y_261_){
_start:
{
uint8_t v___x_263_; 
v___x_263_ = lean_usize_dec_lt(v_i_258_, v_sz_257_);
if (v___x_263_ == 0)
{
uint8_t v_tag_264_; 
v_tag_264_ = 0;
struct lean_results_1 _res = {v_b_259_, v_tag_264_};
return _res;
}
else
{
lean_object* v___x_265_; lean_object* v_a_266_; lean_object* v___y_267_; uint8_t v___y_268_; 
lean_dec_ref(v_b_259_);
v___x_265_ = lean_box(0);
v_a_266_ = lean_array_uget_borrowed(v_as_256_, v_i_258_);
lean_inc(v_a_266_);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_a_266_, v___x_265_);
v___y_267_ = _res.v0;
v___y_268_ = _res.v1;
}
if (v___y_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___y_270_; uint8_t v___y_271_; 
v___x_269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_269_, 0, v___y_267_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(v_tk_255_, v___x_269_, v___y_260_, v___y_261_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
if (v___y_271_ == 0)
{
lean_object* v___x_272_; size_t v___x_273_; size_t v___x_274_; 
lean_dec(v___y_270_);
v___x_272_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___closed__0));
v___x_273_ = ((size_t)1ULL);
v___x_274_ = lean_usize_add(v_i_258_, v___x_273_);
v_i_258_ = v___x_274_;
v_b_259_ = v___x_272_;
goto _start;
}
else
{
uint8_t v_tag_277_; 
v_tag_277_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_277_};
return _res;
}
}
else
{
lean_object* v_ref_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v_tag_283_; 
v_ref_278_ = lean_ctor_get(v___y_260_, 7);
v___x_279_ = lean_io_error_to_string(v___y_267_);
v___x_280_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_inc(v_ref_278_);
v___x_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_282_, 0, v_ref_278_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
v_tag_283_ = 1;
struct lean_results_1 _res = {v___x_282_, v_tag_283_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___boxed(lean_object* v_tk_284_, lean_object* v_as_285_, lean_object* v_sz_286_, lean_object* v_i_287_, lean_object* v_b_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
size_t v_sz_boxed_292_; size_t v_i_boxed_293_; lean_object* v_res_294_; 
v_sz_boxed_292_ = lean_unbox_usize(v_sz_286_);
lean_dec(v_sz_286_);
v_i_boxed_293_ = lean_unbox_usize(v_i_287_);
lean_dec(v_i_287_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10(v_tk_284_, v_as_285_, v_sz_boxed_292_, v_i_boxed_293_, v_b_288_, v___y_289_, v___y_290_);
v_res_294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_294_, 0, _res.v0);
}
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec_ref(v_as_285_);
lean_dec(v_tk_284_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9(lean_object* v_tk_295_, lean_object* v_as_296_, size_t v_sz_297_, size_t v_i_298_, lean_object* v_b_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = lean_usize_dec_lt(v_i_298_, v_sz_297_);
if (v___x_303_ == 0)
{
uint8_t v_tag_304_; 
v_tag_304_ = 0;
struct lean_results_1 _res = {v_b_299_, v_tag_304_};
return _res;
}
else
{
lean_object* v___x_305_; lean_object* v_a_306_; lean_object* v___y_307_; uint8_t v___y_308_; 
lean_dec_ref(v_b_299_);
v___x_305_ = lean_box(0);
v_a_306_ = lean_array_uget_borrowed(v_as_296_, v_i_298_);
lean_inc(v_a_306_);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_a_306_, v___x_305_);
v___y_307_ = _res.v0;
v___y_308_ = _res.v1;
}
if (v___y_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v___x_309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_309_, 0, v___y_307_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(v_tk_295_, v___x_309_, v___y_300_, v___y_301_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
lean_object* v___x_312_; size_t v___x_313_; size_t v___x_314_; 
lean_dec(v___y_310_);
v___x_312_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10___closed__0));
v___x_313_ = ((size_t)1ULL);
v___x_314_ = lean_usize_add(v_i_298_, v___x_313_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9_spec__10(v_tk_295_, v_as_296_, v_sz_297_, v___x_314_, v___x_312_, v___y_300_, v___y_301_);
}
else
{
uint8_t v_tag_317_; 
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_317_};
return _res;
}
}
else
{
lean_object* v_ref_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v_tag_323_; 
v_ref_318_ = lean_ctor_get(v___y_300_, 7);
v___x_319_ = lean_io_error_to_string(v___y_307_);
v___x_320_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
v___x_321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_inc(v_ref_318_);
v___x_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_322_, 0, v_ref_318_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
v_tag_323_ = 1;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9___boxed(lean_object* v_tk_324_, lean_object* v_as_325_, lean_object* v_sz_326_, lean_object* v_i_327_, lean_object* v_b_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
size_t v_sz_boxed_332_; size_t v_i_boxed_333_; lean_object* v_res_334_; 
v_sz_boxed_332_ = lean_unbox_usize(v_sz_326_);
lean_dec(v_sz_326_);
v_i_boxed_333_ = lean_unbox_usize(v_i_327_);
lean_dec(v_i_327_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9(v_tk_324_, v_as_325_, v_sz_boxed_332_, v_i_boxed_333_, v_b_328_, v___y_329_, v___y_330_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec_ref(v_as_325_);
lean_dec(v_tk_324_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5(lean_object* v_init_335_, lean_object* v_tk_336_, lean_object* v_n_337_, lean_object* v_b_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
if (lean_ptr_tag(v_n_337_) == 0)
{
lean_object* v_cs_342_; lean_object* v___x_343_; lean_object* v___x_344_; size_t v_sz_345_; size_t v___x_346_; lean_object* v___y_347_; uint8_t v___y_348_; 
v_cs_342_ = lean_ctor_get(v_n_337_, 0);
v___x_343_ = lean_box(0);
v___x_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_343_);
lean_ctor_set(v___x_344_, 1, v_b_338_);
v_sz_345_ = lean_array_size(v_cs_342_);
v___x_346_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__8(v_init_335_, v_tk_336_, v_cs_342_, v_sz_345_, v___x_346_, v___x_344_, v___y_339_, v___y_340_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
lean_object* v_fst_349_; 
v_fst_349_ = lean_ctor_get(v___y_347_, 0);
if (!lean_is_scalar(v_fst_349_))
{
lean_object* v_val_353_; uint8_t v_tag_354_; 
lean_inc_ref(v_fst_349_);
lean_dec(v___y_347_);
v_val_353_ = lean_ctor_get(v_fst_349_, 0);
lean_inc(v_val_353_);
lean_dec_ref_known(v_fst_349_, 1);
v_tag_354_ = 0;
struct lean_results_1 _res = {v_val_353_, v_tag_354_};
return _res;
}
else
{
lean_object* v_snd_350_; lean_object* v___x_351_; uint8_t v_tag_352_; 
v_snd_350_ = lean_ctor_get(v___y_347_, 1);
lean_inc(v_snd_350_);
lean_dec(v___y_347_);
v___x_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_351_, 0, v_snd_350_);
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_351_, v_tag_352_};
return _res;
}
}
else
{
uint8_t v_tag_355_; 
v_tag_355_ = 1;
struct lean_results_1 _res = {v___y_347_, v_tag_355_};
return _res;
}
}
else
{
lean_object* v_vs_356_; lean_object* v___x_357_; lean_object* v___x_358_; size_t v_sz_359_; size_t v___x_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v_vs_356_ = lean_ctor_get(v_n_337_, 0);
v___x_357_ = lean_box(0);
v___x_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v_b_338_);
v_sz_359_ = lean_array_size(v_vs_356_);
v___x_360_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__9(v_tk_336_, v_vs_356_, v_sz_359_, v___x_360_, v___x_358_, v___y_339_, v___y_340_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
lean_object* v_fst_363_; 
v_fst_363_ = lean_ctor_get(v___y_361_, 0);
if (!lean_is_scalar(v_fst_363_))
{
lean_object* v_val_367_; uint8_t v_tag_368_; 
lean_inc_ref(v_fst_363_);
lean_dec(v___y_361_);
v_val_367_ = lean_ctor_get(v_fst_363_, 0);
lean_inc(v_val_367_);
lean_dec_ref_known(v_fst_363_, 1);
v_tag_368_ = 0;
struct lean_results_1 _res = {v_val_367_, v_tag_368_};
return _res;
}
else
{
lean_object* v_snd_364_; lean_object* v___x_365_; uint8_t v_tag_366_; 
v_snd_364_ = lean_ctor_get(v___y_361_, 1);
lean_inc(v_snd_364_);
lean_dec(v___y_361_);
v___x_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_365_, 0, v_snd_364_);
v_tag_366_ = 0;
struct lean_results_1 _res = {v___x_365_, v_tag_366_};
return _res;
}
}
else
{
uint8_t v_tag_369_; 
v_tag_369_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_369_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__8(lean_object* v_init_370_, lean_object* v_tk_371_, lean_object* v_as_372_, size_t v_sz_373_, size_t v_i_374_, lean_object* v_b_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
uint8_t v___x_379_; 
v___x_379_ = lean_usize_dec_lt(v_i_374_, v_sz_373_);
if (v___x_379_ == 0)
{
uint8_t v_tag_380_; 
v_tag_380_ = 0;
struct lean_results_1 _res = {v_b_375_, v_tag_380_};
return _res;
}
else
{
lean_object* v_snd_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_403_; 
v_snd_381_ = lean_ctor_get(v_b_375_, 1);
v_isSharedCheck_403_ = !lean_is_exclusive(v_b_375_);
if (v_isSharedCheck_403_ == 0)
{
lean_object* v_unused_404_; 
v_unused_404_ = lean_ctor_get(v_b_375_, 0);
lean_dec(v_unused_404_);
v___x_383_ = v_b_375_;
v_isShared_384_ = v_isSharedCheck_403_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_snd_381_);
lean_dec(v_b_375_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_403_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_385_; lean_object* v_a_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v___x_385_ = lean_box(0);
v_a_386_ = lean_array_uget_borrowed(v_as_372_, v_i_374_);
lean_inc(v_snd_381_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5(v_init_370_, v_tk_371_, v_a_386_, v_snd_381_, v___y_376_, v___y_377_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
if (lean_obj_tag(v___y_387_) == 0)
{
lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_389_, 0, v___y_387_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 0, v___x_389_);
v___x_391_ = v___x_383_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_snd_381_);
v___x_391_ = v_reuseFailAlloc_393_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
uint8_t v_tag_392_; 
v_tag_392_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_392_};
return _res;
}
}
else
{
lean_object* v_a_394_; lean_object* v___x_396_; 
lean_dec(v_snd_381_);
v_a_394_ = lean_ctor_get(v___y_387_, 0);
lean_inc(v_a_394_);
lean_dec_ref_known(v___y_387_, 1);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 1, v_a_394_);
lean_ctor_set(v___x_383_, 0, v___x_385_);
v___x_396_ = v___x_383_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_a_394_);
v___x_396_ = v_reuseFailAlloc_401_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
size_t v___x_397_; size_t v___x_398_; 
v___x_397_ = ((size_t)1ULL);
v___x_398_ = lean_usize_add(v_i_374_, v___x_397_);
v_i_374_ = v___x_398_;
v_b_375_ = v___x_396_;
goto _start;
}
}
}
else
{
uint8_t v_tag_402_; 
lean_del_object(v___x_383_);
lean_dec(v_snd_381_);
v_tag_402_ = 1;
struct lean_results_1 _res = {v___y_387_, v_tag_402_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__8___boxed(lean_object* v_init_405_, lean_object* v_tk_406_, lean_object* v_as_407_, lean_object* v_sz_408_, lean_object* v_i_409_, lean_object* v_b_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
size_t v_sz_boxed_414_; size_t v_i_boxed_415_; lean_object* v_res_416_; 
v_sz_boxed_414_ = lean_unbox_usize(v_sz_408_);
lean_dec(v_sz_408_);
v_i_boxed_415_ = lean_unbox_usize(v_i_409_);
lean_dec(v_i_409_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5_spec__8(v_init_405_, v_tk_406_, v_as_407_, v_sz_boxed_414_, v_i_boxed_415_, v_b_410_, v___y_411_, v___y_412_);
v_res_416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_416_, 0, _res.v0);
}
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec_ref(v_as_407_);
lean_dec(v_tk_406_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5___boxed(lean_object* v_init_417_, lean_object* v_tk_418_, lean_object* v_n_419_, lean_object* v_b_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5(v_init_417_, v_tk_418_, v_n_419_, v_b_420_, v___y_421_, v___y_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
lean_dec_ref(v_n_419_);
lean_dec(v_tk_418_);
return v_res_424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11(lean_object* v_tk_428_, lean_object* v_as_429_, size_t v_sz_430_, size_t v_i_431_, lean_object* v_b_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
uint8_t v___x_436_; 
v___x_436_ = lean_usize_dec_lt(v_i_431_, v_sz_430_);
if (v___x_436_ == 0)
{
uint8_t v_tag_437_; 
v_tag_437_ = 0;
struct lean_results_1 _res = {v_b_432_, v_tag_437_};
return _res;
}
else
{
lean_object* v___x_438_; lean_object* v_a_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
lean_dec_ref(v_b_432_);
v___x_438_ = lean_box(0);
v_a_439_ = lean_array_uget_borrowed(v_as_429_, v_i_431_);
lean_inc(v_a_439_);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_a_439_, v___x_438_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_object* v___x_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v___x_442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_442_, 0, v___y_440_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(v_tk_428_, v___x_442_, v___y_433_, v___y_434_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
lean_object* v___x_445_; size_t v___x_446_; size_t v___x_447_; 
lean_dec(v___y_443_);
v___x_445_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___closed__0));
v___x_446_ = ((size_t)1ULL);
v___x_447_ = lean_usize_add(v_i_431_, v___x_446_);
v_i_431_ = v___x_447_;
v_b_432_ = v___x_445_;
goto _start;
}
else
{
uint8_t v_tag_450_; 
v_tag_450_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_450_};
return _res;
}
}
else
{
lean_object* v_ref_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v_tag_456_; 
v_ref_451_ = lean_ctor_get(v___y_433_, 7);
v___x_452_ = lean_io_error_to_string(v___y_440_);
v___x_453_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
v___x_454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
lean_inc(v_ref_451_);
v___x_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_455_, 0, v_ref_451_);
lean_ctor_set(v___x_455_, 1, v___x_454_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___x_455_, v_tag_456_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___boxed(lean_object* v_tk_457_, lean_object* v_as_458_, lean_object* v_sz_459_, lean_object* v_i_460_, lean_object* v_b_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
size_t v_sz_boxed_465_; size_t v_i_boxed_466_; lean_object* v_res_467_; 
v_sz_boxed_465_ = lean_unbox_usize(v_sz_459_);
lean_dec(v_sz_459_);
v_i_boxed_466_ = lean_unbox_usize(v_i_460_);
lean_dec(v_i_460_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11(v_tk_457_, v_as_458_, v_sz_boxed_465_, v_i_boxed_466_, v_b_461_, v___y_462_, v___y_463_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec_ref(v_as_458_);
lean_dec(v_tk_457_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6(lean_object* v_tk_468_, lean_object* v_as_469_, size_t v_sz_470_, size_t v_i_471_, lean_object* v_b_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
uint8_t v___x_476_; 
v___x_476_ = lean_usize_dec_lt(v_i_471_, v_sz_470_);
if (v___x_476_ == 0)
{
uint8_t v_tag_477_; 
v_tag_477_ = 0;
struct lean_results_1 _res = {v_b_472_, v_tag_477_};
return _res;
}
else
{
lean_object* v___x_478_; lean_object* v_a_479_; lean_object* v___y_480_; uint8_t v___y_481_; 
lean_dec_ref(v_b_472_);
v___x_478_ = lean_box(0);
v_a_479_ = lean_array_uget_borrowed(v_as_469_, v_i_471_);
lean_inc(v_a_479_);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_a_479_, v___x_478_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
if (v___y_481_ == 0)
{
lean_object* v___x_482_; lean_object* v___y_483_; uint8_t v___y_484_; 
v___x_482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_482_, 0, v___y_480_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2(v_tk_468_, v___x_482_, v___y_473_, v___y_474_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
if (v___y_484_ == 0)
{
lean_object* v___x_485_; size_t v___x_486_; size_t v___x_487_; 
lean_dec(v___y_483_);
v___x_485_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11___closed__0));
v___x_486_ = ((size_t)1ULL);
v___x_487_ = lean_usize_add(v_i_471_, v___x_486_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6_spec__11(v_tk_468_, v_as_469_, v_sz_470_, v___x_487_, v___x_485_, v___y_473_, v___y_474_);
}
else
{
uint8_t v_tag_490_; 
v_tag_490_ = 1;
struct lean_results_1 _res = {v___y_483_, v_tag_490_};
return _res;
}
}
else
{
lean_object* v_ref_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v_tag_496_; 
v_ref_491_ = lean_ctor_get(v___y_473_, 7);
v___x_492_ = lean_io_error_to_string(v___y_480_);
v___x_493_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
v___x_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_inc(v_ref_491_);
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v_ref_491_);
lean_ctor_set(v___x_495_, 1, v___x_494_);
v_tag_496_ = 1;
struct lean_results_1 _res = {v___x_495_, v_tag_496_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6___boxed(lean_object* v_tk_497_, lean_object* v_as_498_, lean_object* v_sz_499_, lean_object* v_i_500_, lean_object* v_b_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_){
_start:
{
size_t v_sz_boxed_505_; size_t v_i_boxed_506_; lean_object* v_res_507_; 
v_sz_boxed_505_ = lean_unbox_usize(v_sz_499_);
lean_dec(v_sz_499_);
v_i_boxed_506_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6(v_tk_497_, v_as_498_, v_sz_boxed_505_, v_i_boxed_506_, v_b_501_, v___y_502_, v___y_503_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v___y_503_);
lean_dec_ref(v___y_502_);
lean_dec_ref(v_as_498_);
lean_dec(v_tk_497_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3(lean_object* v_tk_508_, lean_object* v_t_509_, lean_object* v_init_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
lean_object* v_root_514_; lean_object* v_tail_515_; lean_object* v___y_516_; uint8_t v___y_517_; 
v_root_514_ = lean_ctor_get(v_t_509_, 0);
v_tail_515_ = lean_ctor_get(v_t_509_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__5(v_init_510_, v_tk_508_, v_root_514_, v_init_510_, v___y_511_, v___y_512_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
if (v___y_517_ == 0)
{
if (lean_obj_tag(v___y_516_) == 0)
{
lean_object* v_a_518_; uint8_t v_tag_519_; 
v_a_518_ = lean_ctor_get(v___y_516_, 0);
lean_inc(v_a_518_);
lean_dec_ref_known(v___y_516_, 1);
v_tag_519_ = 0;
struct lean_results_1 _res = {v_a_518_, v_tag_519_};
return _res;
}
else
{
lean_object* v_a_520_; lean_object* v___x_521_; lean_object* v___x_522_; size_t v_sz_523_; size_t v___x_524_; lean_object* v___y_525_; uint8_t v___y_526_; 
v_a_520_ = lean_ctor_get(v___y_516_, 0);
lean_inc(v_a_520_);
lean_dec_ref_known(v___y_516_, 1);
v___x_521_ = lean_box(0);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
lean_ctor_set(v___x_522_, 1, v_a_520_);
v_sz_523_ = lean_array_size(v_tail_515_);
v___x_524_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3_spec__6(v_tk_508_, v_tail_515_, v_sz_523_, v___x_524_, v___x_522_, v___y_511_, v___y_512_);
v___y_525_ = _res.v0;
v___y_526_ = _res.v1;
}
if (v___y_526_ == 0)
{
lean_object* v_fst_527_; 
v_fst_527_ = lean_ctor_get(v___y_525_, 0);
if (!lean_is_scalar(v_fst_527_))
{
lean_object* v_val_530_; uint8_t v_tag_531_; 
lean_inc_ref(v_fst_527_);
lean_dec(v___y_525_);
v_val_530_ = lean_ctor_get(v_fst_527_, 0);
lean_inc(v_val_530_);
lean_dec_ref_known(v_fst_527_, 1);
v_tag_531_ = 0;
struct lean_results_1 _res = {v_val_530_, v_tag_531_};
return _res;
}
else
{
lean_object* v_snd_528_; uint8_t v_tag_529_; 
v_snd_528_ = lean_ctor_get(v___y_525_, 1);
lean_inc(v_snd_528_);
lean_dec(v___y_525_);
v_tag_529_ = 0;
struct lean_results_1 _res = {v_snd_528_, v_tag_529_};
return _res;
}
}
else
{
uint8_t v_tag_532_; 
v_tag_532_ = 1;
struct lean_results_1 _res = {v___y_525_, v_tag_532_};
return _res;
}
}
}
else
{
uint8_t v_tag_533_; 
v_tag_533_ = 1;
struct lean_results_1 _res = {v___y_516_, v_tag_533_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3___boxed(lean_object* v_tk_534_, lean_object* v_t_535_, lean_object* v_init_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v_res_540_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3(v_tk_534_, v_t_535_, v_init_536_, v___y_537_, v___y_538_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec_ref(v_t_535_);
lean_dec(v_tk_534_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees(lean_object* v_x_551_, lean_object* v_a_552_, lean_object* v_a_553_){
_start:
{
lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_555_ = ((lean_object*)(l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2));
lean_inc(v_x_551_);
v___x_556_ = l_Lean_Syntax_isOfKind(v_x_551_, v___x_555_);
if (v___x_556_ == 0)
{
lean_dec(v_x_551_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__0___redArg();
}
else
{
lean_object* v___x_559_; lean_object* v_tk_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v_infoState_564_; uint8_t v_enabled_565_; 
v___x_559_ = lean_unsigned_to_nat(0u);
v_tk_560_ = l_Lean_Syntax_getArg(v_x_551_, v___x_559_);
v___x_561_ = lean_unsigned_to_nat(2u);
v___x_562_ = l_Lean_Syntax_getArg(v_x_551_, v___x_561_);
lean_dec(v_x_551_);
v___x_563_ = lean_st_ref_get(v_a_553_);
v_infoState_564_ = lean_ctor_get(v___x_563_, 8);
lean_inc_ref(v_infoState_564_);
lean_dec(v___x_563_);
v_enabled_565_ = lean_ctor_get_uint8(v_infoState_564_, sizeof(void*)*3);
lean_dec_ref(v_infoState_564_);
if (v_enabled_565_ == 0)
{
lean_object* v___x_566_; 
lean_dec(v___x_562_);
lean_dec(v_tk_560_);
v___x_566_ = ((lean_object*)(l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__5));
return l_Lean_logError___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__1(v___x_566_, v_a_552_, v_a_553_);
}
else
{
lean_object* v___y_569_; uint8_t v___y_570_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommand(v___x_562_, v_a_552_, v_a_553_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v___x_571_; lean_object* v_infoState_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v_trees_575_; lean_object* v___x_576_; lean_object* v___y_577_; uint8_t v___y_578_; 
lean_dec(v___y_569_);
v___x_571_ = lean_st_ref_get(v_a_553_);
v_infoState_572_ = lean_ctor_get(v___x_571_, 8);
lean_inc_ref(v_infoState_572_);
lean_dec(v___x_571_);
v___x_573_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_572_);
v___x_574_ = lean_task_get_own(v___x_573_);
v_trees_575_ = lean_ctor_get(v___x_574_, 2);
lean_inc_ref(v_trees_575_);
lean_dec(v___x_574_);
v___x_576_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__3(v_tk_560_, v_trees_575_, v___x_576_, v_a_552_, v_a_553_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
lean_dec_ref(v_trees_575_);
lean_dec(v_tk_560_);
if (v___y_578_ == 0)
{
uint8_t v_tag_579_; 
lean_dec(v___y_577_);
v_tag_579_ = 0;
struct lean_results_1 _res = {v___x_576_, v_tag_579_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_577_, v___y_578_};
return _res;
}
}
else
{
lean_dec(v_tk_560_);
struct lean_results_1 _res = {v___y_569_, v___y_570_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___boxed(lean_object* v_x_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v_res_584_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees(v_x_580_, v_a_581_, v_a_582_);
v_res_584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_584_, 0, _res.v0);
}
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
return v_res_584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4(lean_object* v_msgData_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___redArg(v_msgData_585_, v___y_587_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4___boxed(lean_object* v_msgData_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v_res_595_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_Elab_Tactic_InfoTrees_elabInfoTrees_spec__2_spec__3_spec__4(v_msgData_591_, v___y_592_, v___y_593_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
return v_res_595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1(){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; 
v___x_607_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_608_ = ((lean_object*)(l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___closed__2));
v___x_609_ = ((lean_object*)(l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___closed__4));
v___x_610_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_InfoTrees_elabInfoTrees___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_607_, v___x_608_, v___x_609_, v___x_610_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___boxed(lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1();
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
return v_res_614_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_InfoTrees(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_InfoTrees_0__Lean_Elab_Tactic_InfoTrees_elabInfoTrees___regBuiltin_Lean_Elab_Tactic_InfoTrees_elabInfoTrees__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_InfoTrees(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_InfoTrees(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTrees(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_InfoTrees(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_InfoTrees(builtin);
}
#ifdef __cplusplus
}
#endif
