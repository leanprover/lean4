// Lean compiler output
// Module: Lean.Elab.Tactic.BVDecide
// Imports: public import Lean.Meta.Tactic.BVDecide.Main public import Lean.Meta.Tactic.TryThis import Lean.Meta.Tactic.BVDecide.TacticContext import Lean.Meta.Tactic.BVDecide.Normalize import Lean.Meta.Tactic.BVDecide.LRAT.Trim import Lean.Meta.Sym.Util import Lean.Meta.Tactic.Grind.Main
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdx_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkDefaultParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_GrindM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_MVarId_assertHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_delab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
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
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l_System_FilePath_parent(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_TacticContext_new(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifyM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_fileName(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_getDeclName_x3f___redArg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_bvDecide___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Std_Tactic_BVDecide_LRAT_loadLRATProof(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LRAT_trim(lean_object*);
struct lean_results_1 l_Std_Tactic_BVDecide_LRAT_dumpLRATProof(lean_object*, lean_object*, uint8_t);
lean_object* lean_io_create_tempfile();
lean_object* l_Lean_Syntax_mkStrLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "to use `bv_decide`, please include `import Std.Tactic.BVDecide`"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "cannot compute parent directory of `"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__4;
static const lean_array_object l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__5_value;
static const lean_array_object l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lrat"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "could not find declaration name"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "could not find file name"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVTrace_mkContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_mkContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_normalize_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_normalize_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_check_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_check_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_decide_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_decide_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__1___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bvDecide"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(50, 136, 47, 200, 127, 182, 157, 78)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__4_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvTypes"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__6_value),LEAN_SCALAR_PTR_LITERAL(133, 159, 97, 61, 240, 205, 127, 31)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "evalBvDecide"};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(254, 33, 71, 133, 230, 185, 178, 141)}};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tacticHave__"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(57, 244, 114, 225, 1, 158, 79, 25)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "have"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__8_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__10_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__12_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__13_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__14;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__15_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__16 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__16_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__17 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__17_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__17_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__18_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__19 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__19_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__17_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(178, 14, 254, 151, 151, 84, 196, 42)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__20_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__21 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__21_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__22_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__17_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__22 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__22_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__22_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__23 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__23_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__23_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__24 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__24_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__16_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__24_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__25 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__25_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__21_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__25_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__26 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__26_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__19_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__26_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__27 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__27_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__16_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__27_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__28 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__28_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__29 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__29_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__29_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__31 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__31_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__32 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__32_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__33 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__33_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__33_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "by"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__35 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__35_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "bvNormalize"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "bv_normalize"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvCheck"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bv_check"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed__const__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvTrace"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 230, 11, 166, 96, 155, 151, 146)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "evalBvTraceTactic"};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 218, 116, 146, 170, 4, 165, 61)}};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__5_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "This goal can be closed by only applying bv_normalize, no need to keep the LRAT proof around."};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(237, 160, 246, 114, 147, 242, 134, 91)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "evalBvCheckTactic"};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 96, 81, 97, 114, 57, 143, 106)}};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 99, 199, 244, 147, 253, 171, 138)}};
static const lean_object* l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBVNormalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "evalBVNormalize"};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 145, 175, 22, 183, 69, 214, 22)}};
static const lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___boxed(lean_object*);
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_5_);
lean_ctor_set(v___x_6_, 2, v___x_5_);
lean_ctor_set(v___x_6_, 3, v___x_5_);
lean_ctor_set(v___x_6_, 4, v___x_4_);
lean_ctor_set(v___x_6_, 5, v___x_4_);
lean_ctor_set(v___x_6_, 6, v___x_4_);
lean_ctor_set(v___x_6_, 7, v___x_4_);
lean_ctor_set(v___x_6_, 8, v___x_4_);
lean_ctor_set(v___x_6_, 9, v___x_4_);
lean_ctor_set(v___x_6_, 10, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_unsigned_to_nat(32u);
v___x_8_ = lean_mk_empty_array_with_capacity(v___x_7_);
v___x_9_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_10_ = ((size_t)5ULL);
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = lean_unsigned_to_nat(32u);
v___x_13_ = lean_mk_empty_array_with_capacity(v___x_12_);
v___x_14_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__3);
v___x_15_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_15_, 0, v___x_14_);
lean_ctor_set(v___x_15_, 1, v___x_13_);
lean_ctor_set(v___x_15_, 2, v___x_11_);
lean_ctor_set(v___x_15_, 3, v___x_11_);
lean_ctor_set_usize(v___x_15_, 4, v___x_10_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_16_ = lean_box(1);
v___x_17_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__4);
v___x_18_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__1);
v___x_19_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___x_17_);
lean_ctor_set(v___x_19_, 2, v___x_16_);
return v___x_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0(lean_object* v_msgData_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v___x_24_; lean_object* v_toCold_25_; lean_object* v_env_26_; lean_object* v_options_27_; uint8_t v___x_28_; lean_object* v_env_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v_tag_34_; 
v___x_24_ = lean_st_ref_get(v___y_22_);
v_toCold_25_ = lean_ctor_get(v___y_21_, 0);
v_env_26_ = lean_ctor_get(v___x_24_, 0);
lean_inc_ref(v_env_26_);
lean_dec(v___x_24_);
v_options_27_ = lean_ctor_get(v_toCold_25_, 2);
v___x_28_ = 0;
v_env_29_ = l_Lean_Environment_setRecordingDeps(v_env_26_, v___x_28_);
v___x_30_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__2);
v___x_31_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_27_);
v___x_32_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_32_, 0, v_env_29_);
lean_ctor_set(v___x_32_, 1, v___x_30_);
lean_ctor_set(v___x_32_, 2, v___x_31_);
lean_ctor_set(v___x_32_, 3, v_options_27_);
v___x_33_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v_msgData_20_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___boxed(lean_object* v_msgData_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0(v_msgData_35_, v___y_36_, v___y_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg(lean_object* v_msg_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_ref_44_; lean_object* v___y_45_; uint8_t v___y_46_; lean_object* v___x_47_; uint8_t v_tag_48_; 
v_ref_44_ = lean_ctor_get(v___y_41_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0(v_msg_40_, v___y_41_, v___y_42_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
lean_inc(v_ref_44_);
v___x_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_47_, 0, v_ref_44_);
lean_ctor_set(v___x_47_, 1, v___y_45_);
v_tag_48_ = 1;
struct lean_results_1 _res = {v___x_47_, v_tag_48_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg___boxed(lean_object* v_msg_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg(v_msg_49_, v___y_50_, v___y_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_53_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__5(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_62_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__4));
v___x_63_ = l_Lean_stringToMessageData(v___x_62_);
return v___x_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(lean_object* v_a_64_, lean_object* v_a_65_){
_start:
{
lean_object* v___x_67_; lean_object* v_env_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_67_ = lean_st_ref_get(v_a_65_);
v_env_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc_ref(v_env_68_);
lean_dec(v___x_67_);
v___x_69_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__3));
v___x_70_ = l_Lean_Environment_getModuleIdx_x3f(v_env_68_, v___x_69_);
lean_dec_ref(v_env_68_);
if (!lean_is_scalar(v___x_70_))
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
lean_dec_ref_known(v___x_70_, 1);
v___x_74_ = lean_box(0);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
else
{
lean_object* v___x_71_; 
v___x_71_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__5, &l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__5_once, _init_l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__5);
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg(v___x_71_, v_a_64_, v_a_65_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___boxed(lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_){
_start:
{
lean_object* v_res_79_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(v_a_76_, v_a_77_);
v_res_79_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_79_, 0, _res.v0);
}
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
return v_res_79_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0(lean_object* v_00_u03b1_80_, lean_object* v_msg_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___redArg(v_msg_81_, v___y_82_, v___y_83_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0___boxed(lean_object* v_00_u03b1_87_, lean_object* v_msg_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0(v_00_u03b1_87_, v_msg_88_, v___y_89_, v___y_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0(lean_object* v_msgData_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
lean_object* v___x_99_; lean_object* v_env_100_; uint8_t v___x_101_; lean_object* v_env_102_; lean_object* v___x_103_; lean_object* v_toCold_104_; lean_object* v_mctx_105_; lean_object* v_lctx_106_; lean_object* v_options_107_; lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v_tag_110_; 
v___x_99_ = lean_st_ref_get(v___y_97_);
v_env_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc_ref(v_env_100_);
lean_dec(v___x_99_);
v___x_101_ = 0;
v_env_102_ = l_Lean_Environment_setRecordingDeps(v_env_100_, v___x_101_);
v___x_103_ = lean_st_ref_get(v___y_95_);
v_toCold_104_ = lean_ctor_get(v___y_96_, 0);
v_mctx_105_ = lean_ctor_get(v___x_103_, 0);
lean_inc_ref(v_mctx_105_);
lean_dec(v___x_103_);
v_lctx_106_ = lean_ctor_get(v___y_94_, 2);
v_options_107_ = lean_ctor_get(v_toCold_104_, 2);
lean_inc_ref(v_options_107_);
lean_inc_ref(v_lctx_106_);
v___x_108_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_108_, 0, v_env_102_);
lean_ctor_set(v___x_108_, 1, v_mctx_105_);
lean_ctor_set(v___x_108_, 2, v_lctx_106_);
lean_ctor_set(v___x_108_, 3, v_options_107_);
v___x_109_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v_msgData_93_);
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_109_, v_tag_110_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0___boxed(lean_object* v_msgData_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v_res_117_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0(v_msgData_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3(lean_object* v_x_125_, lean_object* v_x_126_){
_start:
{
if (!lean_is_scalar(v_x_126_))
{
lean_object* v_head_127_; lean_object* v_tail_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_150_; 
v_head_127_ = lean_ctor_get(v_x_126_, 0);
v_tail_128_ = lean_ctor_get(v_x_126_, 1);
v_isSharedCheck_150_ = !lean_is_exclusive(v_x_126_);
if (v_isSharedCheck_150_ == 0)
{
v___x_130_ = v_x_126_;
v_isShared_131_ = v_isSharedCheck_150_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_tail_128_);
lean_inc(v_head_127_);
lean_dec(v_x_126_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_150_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v_before_132_; lean_object* v___x_134_; uint8_t v_isShared_135_; uint8_t v_isSharedCheck_148_; 
v_before_132_ = lean_ctor_get(v_head_127_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v_head_127_);
if (v_isSharedCheck_148_ == 0)
{
lean_object* v_unused_149_; 
v_unused_149_ = lean_ctor_get(v_head_127_, 1);
lean_dec(v_unused_149_);
v___x_134_ = v_head_127_;
v_isShared_135_ = v_isSharedCheck_148_;
goto v_resetjp_133_;
}
else
{
lean_inc(v_before_132_);
lean_dec(v_head_127_);
v___x_134_ = lean_box(0);
v_isShared_135_ = v_isSharedCheck_148_;
goto v_resetjp_133_;
}
v_resetjp_133_:
{
lean_object* v___x_136_; lean_object* v___x_138_; 
v___x_136_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__0));
if (v_isShared_135_ == 0)
{
lean_ctor_set_tag(v___x_134_, 8);
lean_ctor_set(v___x_134_, 1, v___x_136_);
lean_ctor_set(v___x_134_, 0, v_x_125_);
v___x_138_ = v___x_134_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_x_125_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v___x_136_);
v___x_138_ = v_reuseFailAlloc_147_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_139_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__3));
if (v_isShared_131_ == 0)
{
lean_ctor_set_tag(v___x_130_, 8);
lean_ctor_set(v___x_130_, 1, v___x_139_);
lean_ctor_set(v___x_130_, 0, v___x_138_);
v___x_141_ = v___x_130_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v___x_139_);
v___x_141_ = v_reuseFailAlloc_146_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_142_ = l_Lean_MessageData_ofSyntax(v_before_132_);
v___x_143_ = l_Lean_indentD(v___x_142_);
v___x_144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_141_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
v_x_125_ = v___x_144_;
v_x_126_ = v_tail_128_;
goto _start;
}
}
}
}
}
else
{
return v_x_125_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2(lean_object* v_opts_151_, lean_object* v_opt_152_){
_start:
{
lean_object* v_name_153_; lean_object* v_defValue_154_; lean_object* v_map_155_; lean_object* v___x_156_; 
v_name_153_ = lean_ctor_get(v_opt_152_, 0);
v_defValue_154_ = lean_ctor_get(v_opt_152_, 1);
v_map_155_ = lean_ctor_get(v_opts_151_, 0);
v___x_156_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_155_, v_name_153_);
if (!lean_is_scalar(v___x_156_))
{
lean_object* v_val_158_; 
v_val_158_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_val_158_);
lean_dec_ref_known(v___x_156_, 1);
if (lean_obj_tag(v_val_158_) == 1)
{
uint8_t v_v_159_; 
v_v_159_ = lean_ctor_get_uint8(v_val_158_, 0);
lean_dec_ref_known(v_val_158_, 0);
return v_v_159_;
}
else
{
uint8_t v___x_160_; 
lean_dec(v_val_158_);
v___x_160_ = lean_unbox(v_defValue_154_);
return v___x_160_;
}
}
else
{
uint8_t v___x_157_; 
v___x_157_ = lean_unbox(v_defValue_154_);
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2___boxed(lean_object* v_opts_161_, lean_object* v_opt_162_){
_start:
{
uint8_t v_res_163_; lean_object* v_r_164_; 
v_res_163_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2(v_opts_161_, v_opt_162_);
lean_dec_ref(v_opt_162_);
lean_dec_ref(v_opts_161_);
v_r_164_ = lean_box(v_res_163_);
return v_r_164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg(lean_object* v_msgData_170_, lean_object* v_macroStack_171_, lean_object* v___y_172_){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_174_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_172_);
v___x_175_ = l_Lean_Elab_pp_macroStack;
v___x_176_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2(v___x_174_, v___x_175_);
lean_dec_ref(v___x_174_);
if (v___x_176_ == 0)
{
uint8_t v_tag_177_; 
lean_dec(v_macroStack_171_);
v_tag_177_ = 0;
struct lean_results_1 _res = {v_msgData_170_, v_tag_177_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_171_))
{
lean_object* v_head_179_; lean_object* v_after_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_195_; 
v_head_179_ = lean_ctor_get(v_macroStack_171_, 0);
lean_inc(v_head_179_);
v_after_180_ = lean_ctor_get(v_head_179_, 1);
v_isSharedCheck_195_ = !lean_is_exclusive(v_head_179_);
if (v_isSharedCheck_195_ == 0)
{
lean_object* v_unused_196_; 
v_unused_196_ = lean_ctor_get(v_head_179_, 0);
lean_dec(v_unused_196_);
v___x_182_ = v_head_179_;
v_isShared_183_ = v_isSharedCheck_195_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_after_180_);
lean_dec(v_head_179_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_195_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_184_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3___closed__0));
if (v_isShared_183_ == 0)
{
lean_ctor_set_tag(v___x_182_, 8);
lean_ctor_set(v___x_182_, 1, v___x_184_);
lean_ctor_set(v___x_182_, 0, v_msgData_170_);
v___x_186_ = v___x_182_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_msgData_170_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___x_184_);
v___x_186_ = v_reuseFailAlloc_194_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v_msgData_191_; lean_object* v___x_192_; uint8_t v_tag_193_; 
v___x_187_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___closed__2));
v___x_188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_186_);
lean_ctor_set(v___x_188_, 1, v___x_187_);
v___x_189_ = l_Lean_MessageData_ofSyntax(v_after_180_);
v___x_190_ = l_Lean_indentD(v___x_189_);
v_msgData_191_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_191_, 0, v___x_188_);
lean_ctor_set(v_msgData_191_, 1, v___x_190_);
v___x_192_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__3(v_msgData_191_, v_macroStack_171_);
v_tag_193_ = 0;
struct lean_results_1 _res = {v___x_192_, v_tag_193_};
return _res;
}
}
}
else
{
uint8_t v_tag_178_; 
v_tag_178_ = 0;
struct lean_results_1 _res = {v_msgData_170_, v_tag_178_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_197_, lean_object* v_macroStack_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
lean_object* v_res_201_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg(v_msgData_197_, v_macroStack_198_, v___y_199_);
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
lean_dec_ref(v___y_199_);
return v_res_201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(lean_object* v_msg_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_ref_210_; lean_object* v_macroStack_211_; lean_object* v___x_212_; lean_object* v___y_213_; uint8_t v___y_214_; lean_object* v___y_215_; uint8_t v___y_216_; lean_object* v___x_217_; uint8_t v_tag_218_; 
v_ref_210_ = lean_ctor_get(v___y_207_, 2);
v_macroStack_211_ = lean_ctor_get(v___y_203_, 1);
v___x_212_ = l_Lean_Elab_getBetterRef(v_ref_210_, v_macroStack_211_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0(v_msg_202_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
lean_inc(v_macroStack_211_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg(v___y_213_, v_macroStack_211_, v___y_207_);
v___y_215_ = _res.v0;
v___y_216_ = _res.v1;
}
v___x_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_212_);
lean_ctor_set(v___x_217_, 1, v___y_215_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg___boxed(lean_object* v_msg_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(v_msg_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_227_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__1(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__0));
v___x_230_ = l_Lean_stringToMessageData(v___x_229_);
return v___x_230_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__3(void){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__2));
v___x_233_ = l_Lean_stringToMessageData(v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir(lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_toCold_241_; lean_object* v_fileName_242_; lean_object* v___x_243_; 
v_toCold_241_ = lean_ctor_get(v_a_238_, 0);
v_fileName_242_ = lean_ctor_get(v_toCold_241_, 0);
lean_inc_ref(v_fileName_242_);
v___x_243_ = l_System_FilePath_parent(v_fileName_242_);
if (lean_obj_tag(v___x_243_) == 1)
{
lean_object* v_val_244_; uint8_t v_tag_245_; 
v_val_244_ = lean_ctor_get(v___x_243_, 0);
lean_inc(v_val_244_);
lean_dec_ref_known(v___x_243_, 1);
v_tag_245_ = 0;
struct lean_results_1 _res = {v_val_244_, v_tag_245_};
return _res;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
lean_dec(v___x_243_);
v___x_246_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__1, &l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__1_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__1);
lean_inc_ref(v_fileName_242_);
v___x_247_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_247_, 0, v_fileName_242_);
v___x_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
v___x_249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_249_, 0, v___x_246_);
lean_ctor_set(v___x_249_, 1, v___x_248_);
v___x_250_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__3, &l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__3_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___closed__3);
v___x_251_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_251_, 0, v___x_249_);
lean_ctor_set(v___x_251_, 1, v___x_250_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(v___x_251_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir___boxed(lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v_res_261_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir(v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_);
v_res_261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_261_, 0, _res.v0);
}
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
return v_res_261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0(lean_object* v_00_u03b1_262_, lean_object* v_msg_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(v_msg_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___boxed(lean_object* v_00_u03b1_273_, lean_object* v_msg_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0(v_00_u03b1_273_, v_msg_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
return v_res_282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1(lean_object* v_msgData_283_, lean_object* v_macroStack_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___redArg(v_msgData_283_, v_macroStack_284_, v___y_289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1___boxed(lean_object* v_msgData_294_, lean_object* v_macroStack_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1(v_msgData_294_, v_macroStack_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec_ref(v___y_296_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext(lean_object* v_lratPath_304_, lean_object* v_cfg_305_, lean_object* v_types_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
lean_object* v___y_314_; uint8_t v___y_315_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir(v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
lean_object* v___x_316_; 
v___x_316_ = l_System_FilePath_join(v___y_314_, v_lratPath_304_);
return l_Lean_Meta_Tactic_BVDecide_TacticContext_new(v___x_316_, v_cfg_305_, v_types_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
}
else
{
uint8_t v_tag_319_; 
lean_dec(v_types_306_);
lean_dec_ref(v_cfg_305_);
lean_dec_ref(v_lratPath_304_);
v_tag_319_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_319_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext___boxed(lean_object* v_lratPath_320_, lean_object* v_cfg_321_, lean_object* v_types_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext(v_lratPath_320_, v_cfg_321_, v_types_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_a_326_);
lean_dec_ref(v_a_325_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___lam__0(lean_object* v_g_331_, lean_object* v___x_332_, lean_object* v___x_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
lean_object* v___y_346_; uint8_t v___y_347_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg(v_g_331_, v___x_332_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
if (v___y_347_ == 0)
{
uint8_t v_tag_348_; 
lean_dec(v___y_346_);
v_tag_348_ = 0;
struct lean_results_1 _res = {v___x_333_, v_tag_348_};
return _res;
}
else
{
uint8_t v_tag_349_; 
v_tag_349_ = 1;
struct lean_results_1 _res = {v___y_346_, v_tag_349_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___lam__0___boxed(lean_object* v_g_350_, lean_object* v___x_351_, lean_object* v___x_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___lam__0(v_g_350_, v___x_351_, v___x_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
lean_dec(v___y_355_);
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck(lean_object* v_g_366_, lean_object* v_hypotheses_367_, lean_object* v_ctx_368_, lean_object* v_epr_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_config_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___f_383_; 
v_config_380_ = lean_ctor_get(v_ctx_368_, 5);
lean_inc_ref(v_config_380_);
v___x_381_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed), 16, 1);
lean_closure_set(v___x_381_, 0, v_ctx_368_);
v___x_382_ = lean_box(0);
v___f_383_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___lam__0___boxed), 15, 3);
lean_closure_set(v___f_383_, 0, v_g_366_);
lean_closure_set(v___f_383_, 1, v___x_381_);
lean_closure_set(v___f_383_, 2, v___x_382_);
return l_Lean_Meta_Tactic_BVDecide_ReifyM_run___redArg(v___f_383_, v_hypotheses_367_, v_config_380_, v_epr_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck___boxed(lean_object* v_g_386_, lean_object* v_hypotheses_387_, lean_object* v_ctx_388_, lean_object* v_epr_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck(v_g_386_, v_hypotheses_387_, v_ctx_388_, v_epr_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec(v_a_398_);
lean_dec_ref(v_a_397_);
lean_dec(v_a_396_);
lean_dec_ref(v_a_395_);
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
return v_res_400_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__0(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_ensureBvDecide_spec__0_spec__0___closed__0);
v___x_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
return v___x_402_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1(void){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__0, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__0_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__0);
v___x_404_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
lean_ctor_set(v___x_404_, 2, v___x_403_);
lean_ctor_set(v___x_404_, 3, v___x_403_);
return v___x_404_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__2(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_box(0);
v___x_406_ = lean_unsigned_to_nat(16u);
v___x_407_ = lean_mk_array(v___x_406_, v___x_405_);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__2, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__2_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__2);
v___x_409_ = lean_unsigned_to_nat(0u);
v___x_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
lean_ctor_set(v___x_410_, 1, v___x_408_);
return v___x_410_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__4(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3);
v___x_412_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_ctor_set(v___x_412_, 2, v___x_411_);
lean_ctor_set(v___x_412_, 3, v___x_411_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__7(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_417_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__6));
v___x_418_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__3);
v___x_419_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
lean_ctor_set(v___x_419_, 2, v___x_418_);
lean_ctor_set(v___x_419_, 3, v___x_418_);
lean_ctor_set(v___x_419_, 4, v___x_417_);
lean_ctor_set(v___x_419_, 5, v___x_417_);
lean_ctor_set(v___x_419_, 6, v___x_418_);
return v___x_419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck(lean_object* v_target_420_, lean_object* v_ctx_421_, lean_object* v_warn_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___y_443_; lean_object* v___y_447_; uint8_t v___y_448_; 
lean_inc_ref(v_ctx_421_);
v___x_433_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_ctx_421_);
v___x_434_ = lean_box(0);
v___x_435_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1);
v___x_436_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__4, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__4);
v___x_437_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__5));
v___x_438_ = 0;
v___x_439_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__7, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__7_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__7);
v___x_440_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_440_, 0, v___x_435_);
lean_ctor_set(v___x_440_, 1, v___x_436_);
lean_ctor_set(v___x_440_, 2, v_target_420_);
lean_ctor_set(v___x_440_, 3, v___x_437_);
lean_ctor_set(v___x_440_, 4, v___x_439_);
lean_ctor_set_uint8(v___x_440_, sizeof(void*)*5, v___x_438_);
v___x_441_ = lean_st_mk_ref(v___x_440_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_434_, v___x_433_, v___x_441_, v_a_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
lean_dec_ref(v___x_433_);
if (v___y_448_ == 0)
{
uint8_t v___x_449_; 
v___x_449_ = lean_unbox(v___y_447_);
lean_dec(v___y_447_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; lean_object* v_eprBvProblem_451_; lean_object* v___x_452_; lean_object* v_target_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v_hypotheses_456_; lean_object* v___x_457_; 
lean_dec_ref(v_warn_422_);
v___x_450_ = lean_st_ref_get(v___x_441_);
v_eprBvProblem_451_ = lean_ctor_get(v___x_450_, 4);
lean_inc_ref(v_eprBvProblem_451_);
lean_dec(v___x_450_);
v___x_452_ = lean_st_ref_get(v___x_441_);
v_target_453_ = lean_ctor_get(v___x_452_, 2);
lean_inc_ref(v_target_453_);
lean_dec(v___x_452_);
v___x_454_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_453_);
lean_dec_ref(v_target_453_);
v___x_455_ = lean_st_ref_get(v___x_441_);
v_hypotheses_456_ = lean_ctor_get(v___x_455_, 3);
lean_inc_ref(v_hypotheses_456_);
lean_dec(v___x_455_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_bvCheck(v___x_454_, v_hypotheses_456_, v_ctx_421_, v_eprBvProblem_451_, v_a_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
v___x_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_457_, 0, _res.v0);
}
v___y_443_ = v___x_457_;
goto v___jp_442_;
}
else
{
lean_object* v___x_458_; 
lean_dec_ref(v_ctx_421_);
lean_inc(v_a_431_);
lean_inc_ref(v_a_430_);
lean_inc(v_a_429_);
lean_inc_ref(v_a_428_);
v___x_458_ = lean_apply_5(v_warn_422_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, lean_box(0));
v___y_443_ = v___x_458_;
goto v___jp_442_;
}
}
else
{
uint8_t v_tag_459_; 
lean_dec(v___x_441_);
lean_dec_ref(v_warn_422_);
lean_dec_ref(v_ctx_421_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_447_, v_tag_459_};
return _res;
}
v___jp_442_:
{
if (lean_ptr_tag(v___y_443_) == 0)
{
lean_object* v_a_444_; lean_object* v___x_445_; uint8_t v_tag_446_; 
v_a_444_ = lean_ctor_get(v___y_443_, 0);
lean_inc(v_a_444_);
lean_dec_ref_known(v___y_443_, 1);
v___x_445_ = lean_st_ref_get(v___x_441_);
lean_dec(v___x_441_);
lean_dec(v___x_445_);
v_tag_446_ = 0;
struct lean_results_1 _res = {v_a_444_, v_tag_446_};
return _res;
}
else
{
lean_dec(v___x_441_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_443_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_443_);
lean_dec_ref(v___y_443_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___boxed(lean_object* v_target_460_, lean_object* v_ctx_461_, lean_object* v_warn_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
lean_object* v_res_473_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck(v_target_460_, v_ctx_461_, v_warn_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_);
v_res_473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_473_, 0, _res.v0);
}
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
return v_res_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg(lean_object* v___y_474_){
_start:
{
lean_object* v_ref_476_; uint8_t v___x_477_; lean_object* v___x_478_; 
v_ref_476_ = lean_ctor_get(v___y_474_, 2);
v___x_477_ = 0;
v___x_478_ = l_Lean_Syntax_getPos_x3f(v_ref_476_, v___x_477_);
if (!lean_is_scalar(v___x_478_))
{
lean_object* v_val_481_; uint8_t v_tag_482_; 
v_val_481_ = lean_ctor_get(v___x_478_, 0);
lean_inc(v_val_481_);
lean_dec_ref_known(v___x_478_, 1);
v_tag_482_ = 0;
struct lean_results_1 _res = {v_val_481_, v_tag_482_};
return _res;
}
else
{
lean_object* v___x_479_; uint8_t v_tag_480_; 
v___x_479_ = lean_unsigned_to_nat(0u);
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_479_, v_tag_480_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg___boxed(lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
{
struct lean_results_1 _res = l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg(v___y_483_);
v_res_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_485_, 0, _res.v0);
}
lean_dec_ref(v___y_483_);
return v_res_485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0(lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
return l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg(v___y_490_);
}
}
LEAN_EXPORT lean_object* l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___boxed(lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0(v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
return v_res_502_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__3(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__2));
v___x_507_ = l_Lean_stringToMessageData(v___x_506_);
return v___x_507_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5(void){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__4));
v___x_510_ = l_Lean_stringToMessageData(v___x_509_);
return v___x_510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName(lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
lean_object* v_toCold_518_; lean_object* v_fileName_519_; lean_object* v_fileMap_520_; lean_object* v___x_521_; 
v_toCold_518_ = lean_ctor_get(v_a_515_, 0);
v_fileName_519_ = lean_ctor_get(v_toCold_518_, 0);
v_fileMap_520_ = lean_ctor_get(v_toCold_518_, 1);
lean_inc_ref(v_fileName_519_);
v___x_521_ = l_System_FilePath_fileName(v_fileName_519_);
if (lean_obj_tag(v___x_521_) == 1)
{
lean_object* v_val_522_; lean_object* v___y_523_; uint8_t v___y_524_; 
v_val_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_val_522_);
lean_dec_ref_known(v___x_521_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Term_getDeclName_x3f___redArg(v_a_511_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
if (v___y_524_ == 0)
{
if (lean_obj_tag(v___y_523_) == 1)
{
lean_object* v_val_525_; lean_object* v___y_526_; uint8_t v___y_527_; lean_object* v___x_528_; lean_object* v_line_529_; lean_object* v_column_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v_tag_544_; 
v_val_525_ = lean_ctor_get(v___y_523_, 0);
lean_inc(v_val_525_);
lean_dec_ref_known(v___y_523_, 1);
{
struct lean_results_1 _res = l_Lean_getRefPos___at___00Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName_spec__0___redArg(v_a_515_);
v___y_526_ = _res.v0;
v___y_527_ = _res.v1;
}
lean_inc_ref(v_fileMap_520_);
v___x_528_ = l_Lean_FileMap_toPosition(v_fileMap_520_, v___y_526_);
lean_dec(v___y_526_);
v_line_529_ = lean_ctor_get(v___x_528_, 0);
lean_inc(v_line_529_);
v_column_530_ = lean_ctor_get(v___x_528_, 1);
lean_inc(v_column_530_);
lean_dec_ref(v___x_528_);
v___x_531_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__0));
v___x_532_ = lean_string_append(v_val_522_, v___x_531_);
v___x_533_ = 1;
v___x_534_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_525_, v___x_533_);
v___x_535_ = lean_string_append(v___x_532_, v___x_534_);
lean_dec_ref(v___x_534_);
v___x_536_ = lean_string_append(v___x_535_, v___x_531_);
v___x_537_ = l_Nat_reprFast(v_line_529_);
lean_dec(v_line_529_);
v___x_538_ = lean_string_append(v___x_536_, v___x_537_);
lean_dec_ref(v___x_537_);
v___x_539_ = lean_string_append(v___x_538_, v___x_531_);
v___x_540_ = l_Nat_reprFast(v_column_530_);
lean_dec(v_column_530_);
v___x_541_ = lean_string_append(v___x_539_, v___x_540_);
lean_dec_ref(v___x_540_);
v___x_542_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__1));
v___x_543_ = lean_string_append(v___x_541_, v___x_542_);
v_tag_544_ = 0;
struct lean_results_1 _res = {v___x_543_, v_tag_544_};
return _res;
}
else
{
lean_object* v___x_545_; 
lean_dec(v___y_523_);
lean_dec(v_val_522_);
v___x_545_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__3, &l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__3_once, _init_l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__3);
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(v___x_545_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
}
}
else
{
uint8_t v_tag_548_; 
lean_dec(v_val_522_);
v_tag_548_ = 1;
struct lean_results_1 _res = {v___y_523_, v_tag_548_};
return _res;
}
}
else
{
lean_object* v___x_549_; 
lean_dec(v___x_521_);
v___x_549_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5, &l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5_once, _init_l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5);
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0___redArg(v___x_549_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___boxed(lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName(v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVTrace_mkContext(lean_object* v_cfg_560_, lean_object* v_types_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_){
_start:
{
lean_object* v___y_569_; uint8_t v___y_570_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName(v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
return l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext(v___y_569_, v_cfg_560_, v_types_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
}
else
{
uint8_t v_tag_573_; 
lean_dec(v_types_561_);
lean_dec_ref(v_cfg_560_);
v_tag_573_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_mkContext___boxed(lean_object* v_cfg_574_, lean_object* v_types_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVTrace_mkContext(v_cfg_574_, v_types_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v_a_581_);
lean_dec_ref(v_a_580_);
lean_dec(v_a_579_);
lean_dec_ref(v_a_578_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorIdx___impl(lean_object* v_x_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = lean_obj_tag_nat(v_x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorIdx___impl___boxed(lean_object* v_x_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorIdx___impl(v_x_586_);
lean_dec(v_x_586_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(lean_object* v_t_588_, lean_object* v_k_589_){
_start:
{
if (lean_obj_tag(v_t_588_) == 1)
{
lean_object* v_path_590_; lean_object* v___x_591_; 
v_path_590_ = lean_ctor_get(v_t_588_, 0);
lean_inc_ref(v_path_590_);
lean_dec_ref_known(v_t_588_, 1);
v___x_591_ = lean_apply_1(v_k_589_, v_path_590_);
return v___x_591_;
}
else
{
lean_dec(v_t_588_);
return v_k_589_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim(lean_object* v_motive_592_, lean_object* v_ctorIdx_593_, lean_object* v_t_594_, lean_object* v_h_595_, lean_object* v_k_596_){
_start:
{
lean_object* v___x_597_; 
v___x_597_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_594_, v_k_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___boxed(lean_object* v_motive_598_, lean_object* v_ctorIdx_599_, lean_object* v_t_600_, lean_object* v_h_601_, lean_object* v_k_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim(v_motive_598_, v_ctorIdx_599_, v_t_600_, v_h_601_, v_k_602_);
lean_dec(v_ctorIdx_599_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_normalize_elim___redArg(lean_object* v_t_604_, lean_object* v_normalize_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_604_, v_normalize_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_normalize_elim(lean_object* v_motive_607_, lean_object* v_t_608_, lean_object* v_h_609_, lean_object* v_normalize_610_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_608_, v_normalize_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_check_elim___redArg(lean_object* v_t_612_, lean_object* v_check_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_612_, v_check_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_check_elim(lean_object* v_motive_615_, lean_object* v_t_616_, lean_object* v_h_617_, lean_object* v_check_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_616_, v_check_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_decide_elim___redArg(lean_object* v_t_620_, lean_object* v_decide_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_620_, v_decide_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_decide_elim(lean_object* v_motive_623_, lean_object* v_t_624_, lean_object* v_h_625_, lean_object* v_decide_626_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Lean_Elab_Tactic_BVDecide_BVTrace_TraceAction_ctorElim___redArg(v_t_624_, v_decide_626_);
return v___x_627_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___lam__0(lean_object* v_x_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
lean_object* v___x_639_; 
lean_inc(v___y_633_);
lean_inc_ref(v___y_632_);
lean_inc(v___y_631_);
lean_inc_ref(v___y_630_);
lean_inc(v___y_629_);
v___x_639_ = lean_apply_10(v_x_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_639_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_639_);
lean_dec_ref(v___x_639_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___lam__0___boxed(lean_object* v_x_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v_res_651_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___lam__0(v_x_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
return v_res_651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg(lean_object* v_mvarId_652_, lean_object* v_x_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_){
_start:
{
lean_object* v___f_664_; lean_object* v___y_665_; uint8_t v___y_666_; 
lean_inc(v___y_658_);
lean_inc_ref(v___y_657_);
lean_inc(v___y_656_);
lean_inc_ref(v___y_655_);
lean_inc(v___y_654_);
v___f_664_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_664_, 0, v_x_653_);
lean_closure_set(v___f_664_, 1, v___y_654_);
lean_closure_set(v___f_664_, 2, v___y_655_);
lean_closure_set(v___f_664_, 3, v___y_656_);
lean_closure_set(v___f_664_, 4, v___y_657_);
lean_closure_set(v___f_664_, 5, v___y_658_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_652_, v___f_664_, v___y_659_, v___y_660_, v___y_661_, v___y_662_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
if (v___y_666_ == 0)
{
struct lean_results_1 _res = {v___y_665_, v___y_666_};
return _res;
}
else
{
uint8_t v_tag_667_; 
v_tag_667_ = 1;
struct lean_results_1 _res = {v___y_665_, v_tag_667_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg___boxed(lean_object* v_mvarId_668_, lean_object* v_x_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
lean_object* v_res_680_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg(v_mvarId_668_, v_x_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_);
v_res_680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_680_, 0, _res.v0);
}
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1(lean_object* v_00_u03b1_681_, lean_object* v_mvarId_682_, lean_object* v_x_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg(v_mvarId_682_, v_x_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___boxed(lean_object* v_00_u03b1_696_, lean_object* v_mvarId_697_, lean_object* v_x_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1(v_00_u03b1_696_, v_mvarId_697_, v_x_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec_ref(v___y_702_);
lean_dec(v___y_701_);
lean_dec_ref(v___y_700_);
lean_dec(v___y_699_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg(lean_object* v_e_710_){
_start:
{
if (lean_ptr_tag(v_e_710_) == 0)
{
lean_object* v_a_712_; lean_object* v___x_713_; uint8_t v_tag_714_; 
v_a_712_ = lean_ctor_get(v_e_710_, 0);
lean_inc(v_a_712_);
lean_dec_ref_known(v_e_710_, 1);
v___x_713_ = lean_mk_io_user_error(v_a_712_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
else
{
lean_object* v_a_715_; uint8_t v_tag_716_; 
v_a_715_ = lean_ctor_get(v_e_710_, 0);
lean_inc(v_a_715_);
lean_dec_ref_known(v_e_710_, 1);
v_tag_716_ = 0;
struct lean_results_1 _res = {v_a_715_, v_tag_716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg___boxed(lean_object* v_e_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg(v_e_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
return v_res_719_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2(lean_object* v_00_u03b1_720_, lean_object* v_e_721_){
_start:
{
return l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg(v_e_721_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___boxed(lean_object* v_00_u03b1_725_, lean_object* v_e_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2(v_00_u03b1_725_, v_e_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
return v_res_728_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg(lean_object* v_msg_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_ref_735_; lean_object* v___y_736_; uint8_t v___y_737_; lean_object* v___x_738_; uint8_t v_tag_739_; 
v_ref_735_ = lean_ctor_get(v___y_732_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0(v_msg_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
lean_inc(v_ref_735_);
v___x_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_738_, 0, v_ref_735_);
lean_ctor_set(v___x_738_, 1, v___y_736_);
v_tag_739_ = 1;
struct lean_results_1 _res = {v___x_738_, v_tag_739_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg___boxed(lean_object* v_msg_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg(v_msg_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
return v_res_746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace(lean_object* v_target_749_, lean_object* v_ctx_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_exprDef_761_; lean_object* v_certDef_762_; lean_object* v_reflectionDef_763_; lean_object* v_solver_764_; lean_object* v_lratPath_765_; lean_object* v_config_766_; lean_object* v_restrictedTypes_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_897_; 
v_exprDef_761_ = lean_ctor_get(v_ctx_750_, 0);
v_certDef_762_ = lean_ctor_get(v_ctx_750_, 1);
v_reflectionDef_763_ = lean_ctor_get(v_ctx_750_, 2);
v_solver_764_ = lean_ctor_get(v_ctx_750_, 3);
v_lratPath_765_ = lean_ctor_get(v_ctx_750_, 4);
v_config_766_ = lean_ctor_get(v_ctx_750_, 5);
v_restrictedTypes_767_ = lean_ctor_get(v_ctx_750_, 6);
v_isSharedCheck_897_ = !lean_is_exclusive(v_ctx_750_);
if (v_isSharedCheck_897_ == 0)
{
v___x_769_ = v_ctx_750_;
v_isShared_770_ = v_isSharedCheck_897_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_restrictedTypes_767_);
lean_inc(v_config_766_);
lean_inc(v_lratPath_765_);
lean_inc(v_solver_764_);
lean_inc(v_reflectionDef_763_);
lean_inc(v_certDef_762_);
lean_inc(v_exprDef_761_);
lean_dec(v_ctx_750_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_897_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v_timeout_796_; uint8_t v_trimProofs_797_; uint8_t v_binaryProofs_798_; uint8_t v_acNf_799_; uint8_t v_andFlattening_800_; uint8_t v_embeddedConstraintSubst_801_; uint8_t v_structures_802_; uint8_t v_fixedInt_803_; uint8_t v_enums_804_; uint8_t v_graphviz_805_; lean_object* v_maxSteps_806_; uint8_t v_shortCircuit_807_; uint8_t v_solverMode_808_; uint8_t v_uf_809_; lean_object* v_cegarRounds_810_; uint8_t v_epr_811_; uint8_t v_eprSymBreak_812_; uint8_t v_eprProjections_813_; uint8_t v_eprRepairStratification_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_896_; 
v_timeout_796_ = lean_ctor_get(v_config_766_, 0);
v_trimProofs_797_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3);
v_binaryProofs_798_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 1);
v_acNf_799_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 2);
v_andFlattening_800_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_801_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 4);
v_structures_802_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 5);
v_fixedInt_803_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 6);
v_enums_804_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 7);
v_graphviz_805_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 8);
v_maxSteps_806_ = lean_ctor_get(v_config_766_, 1);
v_shortCircuit_807_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 9);
v_solverMode_808_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 10);
v_uf_809_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 11);
v_cegarRounds_810_ = lean_ctor_get(v_config_766_, 2);
v_epr_811_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 12);
v_eprSymBreak_812_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 13);
v_eprProjections_813_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 14);
v_eprRepairStratification_814_ = lean_ctor_get_uint8(v_config_766_, sizeof(void*)*3 + 15);
v_isSharedCheck_896_ = !lean_is_exclusive(v_config_766_);
if (v_isSharedCheck_896_ == 0)
{
v___x_816_ = v_config_766_;
v_isShared_817_ = v_isSharedCheck_896_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_cegarRounds_810_);
lean_inc(v_maxSteps_806_);
lean_inc(v_timeout_796_);
lean_dec(v_config_766_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_896_;
goto v_resetjp_815_;
}
v___jp_771_:
{
lean_object* v___x_781_; 
v___x_781_ = l_System_FilePath_fileName(v_lratPath_765_);
if (lean_obj_tag(v___x_781_) == 1)
{
lean_object* v_val_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_792_; 
v_val_782_ = lean_ctor_get(v___x_781_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v___x_781_);
if (v_isSharedCheck_792_ == 0)
{
v___x_784_ = v___x_781_;
v_isShared_785_ = v_isSharedCheck_792_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_val_782_);
lean_dec(v___x_781_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_792_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_786_; lean_object* v___x_788_; 
v___x_786_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace___closed__0));
if (v_isShared_785_ == 0)
{
v___x_788_ = v___x_784_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_val_782_);
v___x_788_ = v_reuseFailAlloc_791_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_789_; uint8_t v_tag_790_; 
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_786_);
lean_ctor_set(v___x_789_, 1, v___x_788_);
v_tag_790_ = 0;
struct lean_results_1 _res = {v___x_789_, v_tag_790_};
return _res;
}
}
}
else
{
lean_object* v___x_793_; 
lean_dec(v___x_781_);
v___x_793_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5, &l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5_once, _init_l_Lean_Elab_Tactic_BVDecide_BVTrace_getLratFileName___closed__5);
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg(v___x_793_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
}
}
v_resetjp_815_:
{
lean_object* v___x_818_; uint8_t v___x_819_; lean_object* v___x_821_; 
v___x_818_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_749_);
v___x_819_ = 0;
if (v_isShared_817_ == 0)
{
v___x_821_ = v___x_816_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_timeout_796_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_maxSteps_806_);
lean_ctor_set(v_reuseFailAlloc_895_, 2, v_cegarRounds_810_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 1, v_binaryProofs_798_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 2, v_acNf_799_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 3, v_andFlattening_800_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_801_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 5, v_structures_802_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 6, v_fixedInt_803_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 7, v_enums_804_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 8, v_graphviz_805_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 9, v_shortCircuit_807_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 10, v_solverMode_808_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 11, v_uf_809_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 12, v_epr_811_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 13, v_eprSymBreak_812_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 14, v_eprProjections_813_);
lean_ctor_set_uint8(v_reuseFailAlloc_895_, sizeof(void*)*3 + 15, v_eprRepairStratification_814_);
v___x_821_ = v_reuseFailAlloc_895_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
lean_object* v___x_823_; 
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*3, v___x_819_);
lean_inc_ref(v_lratPath_765_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 5, v___x_821_);
v___x_823_ = v___x_769_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v_exprDef_761_);
lean_ctor_set(v_reuseFailAlloc_894_, 1, v_certDef_762_);
lean_ctor_set(v_reuseFailAlloc_894_, 2, v_reflectionDef_763_);
lean_ctor_set(v_reuseFailAlloc_894_, 3, v_solver_764_);
lean_ctor_set(v_reuseFailAlloc_894_, 4, v_lratPath_765_);
lean_ctor_set(v_reuseFailAlloc_894_, 5, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_894_, 6, v_restrictedTypes_767_);
v___x_823_ = v_reuseFailAlloc_894_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v___x_824_; lean_object* v___y_825_; uint8_t v___y_826_; 
v___x_824_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_bvDecide___boxed), 12, 2);
lean_closure_set(v___x_824_, 0, v_target_749_);
lean_closure_set(v___x_824_, 1, v___x_823_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg(v___x_818_, v___x_824_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
if (v___y_826_ == 0)
{
lean_object* v_lratCert_827_; 
v_lratCert_827_ = lean_ctor_get(v___y_825_, 1);
lean_inc(v_lratCert_827_);
if (!lean_is_scalar(v_lratCert_827_))
{
lean_object* v_lemmas_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_891_; 
v_lemmas_839_ = lean_ctor_get(v___y_825_, 0);
v_isSharedCheck_891_ = !lean_is_exclusive(v___y_825_);
if (v_isSharedCheck_891_ == 0)
{
lean_object* v_unused_892_; 
v_unused_892_ = lean_ctor_get(v___y_825_, 1);
lean_dec(v_unused_892_);
v___x_841_ = v___y_825_;
v_isShared_842_ = v_isSharedCheck_891_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_lemmas_839_);
lean_dec(v___y_825_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_891_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_889_; 
v_isSharedCheck_889_ = !lean_is_exclusive(v_lratCert_827_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; 
v_unused_890_ = lean_ctor_get(v_lratCert_827_, 0);
lean_dec(v_unused_890_);
v___x_844_ = v_lratCert_827_;
v_isShared_845_ = v_isSharedCheck_889_;
goto v_resetjp_843_;
}
else
{
lean_dec(v_lratCert_827_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_889_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_846_ = lean_array_get_size(v_lemmas_839_);
v___x_847_ = lean_unsigned_to_nat(0u);
v___x_848_ = lean_nat_dec_eq(v___x_846_, v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; lean_object* v___x_851_; 
lean_del_object(v___x_844_);
lean_dec_ref(v_lratPath_765_);
v___x_849_ = lean_box(2);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_849_);
v___x_851_ = v___x_841_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_lemmas_839_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_853_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
uint8_t v_tag_852_; 
v_tag_852_ = 0;
struct lean_results_1 _res = {v___x_851_, v_tag_852_};
return _res;
}
}
else
{
lean_dec_ref(v_lemmas_839_);
if (v_trimProofs_797_ == 0)
{
lean_del_object(v___x_844_);
lean_del_object(v___x_841_);
v___y_772_ = v_a_751_;
v___y_773_ = v_a_752_;
v___y_774_ = v_a_753_;
v___y_775_ = v_a_754_;
v___y_776_ = v_a_755_;
v___y_777_ = v_a_756_;
v___y_778_ = v_a_757_;
v___y_779_ = v_a_758_;
v___y_780_ = v_a_759_;
goto v___jp_771_;
}
else
{
lean_object* v_ref_854_; lean_object* v___y_855_; uint8_t v___y_856_; 
v_ref_854_ = lean_ctor_get(v_a_758_, 2);
{
struct lean_results_1 _res = l_Std_Tactic_BVDecide_LRAT_loadLRATProof(v_lratPath_765_);
v___y_855_ = _res.v0;
v___y_856_ = _res.v1;
}
if (v___y_856_ == 0)
{
lean_object* v___x_857_; lean_object* v___y_858_; uint8_t v___y_859_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LRAT_trim(v___y_855_);
v___x_857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_857_, 0, _res.v0);
}
lean_dec(v___y_855_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__2___redArg(v___x_857_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
lean_object* v___y_860_; uint8_t v___y_861_; 
{
struct lean_results_1 _res = l_Std_Tactic_BVDecide_LRAT_dumpLRATProof(v_lratPath_765_, v___y_858_, v_binaryProofs_798_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
lean_dec(v___y_858_);
if (v___y_861_ == 0)
{
lean_dec(v___y_860_);
lean_del_object(v___x_844_);
lean_del_object(v___x_841_);
v___y_772_ = v_a_751_;
v___y_773_ = v_a_752_;
v___y_774_ = v_a_753_;
v___y_775_ = v_a_754_;
v___y_776_ = v_a_755_;
v___y_777_ = v_a_756_;
v___y_778_ = v_a_757_;
v___y_779_ = v_a_758_;
v___y_780_ = v_a_759_;
goto v___jp_771_;
}
else
{
lean_object* v___x_862_; lean_object* v___x_864_; 
lean_dec_ref(v_lratPath_765_);
v___x_862_ = lean_io_error_to_string(v___y_860_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 3);
lean_ctor_set(v___x_844_, 0, v___x_862_);
v___x_864_ = v___x_844_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v___x_862_);
v___x_864_ = v_reuseFailAlloc_870_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_inc(v_ref_854_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_865_);
lean_ctor_set(v___x_841_, 0, v_ref_854_);
v___x_867_ = v___x_841_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_ref_854_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v___x_865_);
v___x_867_ = v_reuseFailAlloc_869_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
uint8_t v_tag_868_; 
v_tag_868_ = 1;
struct lean_results_1 _res = {v___x_867_, v_tag_868_};
return _res;
}
}
}
}
else
{
lean_object* v___x_871_; lean_object* v___x_873_; 
lean_dec_ref(v_lratPath_765_);
v___x_871_ = lean_io_error_to_string(v___y_858_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 3);
lean_ctor_set(v___x_844_, 0, v___x_871_);
v___x_873_ = v___x_844_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v___x_871_);
v___x_873_ = v_reuseFailAlloc_879_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
lean_inc(v_ref_854_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_874_);
lean_ctor_set(v___x_841_, 0, v_ref_854_);
v___x_876_ = v___x_841_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_ref_854_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v___x_874_);
v___x_876_ = v_reuseFailAlloc_878_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
uint8_t v_tag_877_; 
v_tag_877_ = 1;
struct lean_results_1 _res = {v___x_876_, v_tag_877_};
return _res;
}
}
}
}
else
{
lean_object* v___x_880_; lean_object* v___x_882_; 
lean_dec_ref(v_lratPath_765_);
v___x_880_ = lean_io_error_to_string(v___y_855_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 3);
lean_ctor_set(v___x_844_, 0, v___x_880_);
v___x_882_ = v___x_844_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_880_);
v___x_882_ = v_reuseFailAlloc_888_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
lean_object* v___x_883_; lean_object* v___x_885_; 
v___x_883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_883_, 0, v___x_882_);
lean_inc(v_ref_854_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_883_);
lean_ctor_set(v___x_841_, 0, v_ref_854_);
v___x_885_ = v___x_841_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_ref_854_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v___x_883_);
v___x_885_ = v_reuseFailAlloc_887_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
uint8_t v_tag_886_; 
v_tag_886_ = 1;
struct lean_results_1 _res = {v___x_885_, v_tag_886_};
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
lean_object* v_lemmas_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_837_; 
lean_dec_ref(v_lratPath_765_);
v_lemmas_828_ = lean_ctor_get(v___y_825_, 0);
v_isSharedCheck_837_ = !lean_is_exclusive(v___y_825_);
if (v_isSharedCheck_837_ == 0)
{
lean_object* v_unused_838_; 
v_unused_838_ = lean_ctor_get(v___y_825_, 1);
lean_dec(v_unused_838_);
v___x_830_ = v___y_825_;
v_isShared_831_ = v_isSharedCheck_837_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_lemmas_828_);
lean_dec(v___y_825_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_837_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_832_; lean_object* v___x_834_; 
v___x_832_ = lean_box(0);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 1, v___x_832_);
v___x_834_ = v___x_830_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_lemmas_828_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v___x_832_);
v___x_834_ = v_reuseFailAlloc_836_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
uint8_t v_tag_835_; 
v_tag_835_ = 0;
struct lean_results_1 _res = {v___x_834_, v_tag_835_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_893_; 
lean_dec_ref(v_lratPath_765_);
v_tag_893_ = 1;
struct lean_results_1 _res = {v___y_825_, v_tag_893_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace___boxed(lean_object* v_target_898_, lean_object* v_ctx_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_){
_start:
{
lean_object* v_res_910_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace(v_target_898_, v_ctx_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_, v_a_907_, v_a_908_);
v_res_910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_910_, 0, _res.v0);
}
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
lean_dec(v_a_906_);
lean_dec_ref(v_a_905_);
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
return v_res_910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0(lean_object* v_00_u03b1_911_, lean_object* v_msg_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___redArg(v_msg_912_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0___boxed(lean_object* v_00_u03b1_925_, lean_object* v_msg_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__0(v_00_u03b1_925_, v_msg_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
v_res_937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_937_, 0, _res.v0);
}
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
lean_dec_ref(v___y_930_);
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
return v_res_937_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_938_ = lean_box(0);
v___x_939_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_940_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
lean_ctor_set(v___x_940_, 1, v___x_938_);
return v___x_940_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg(){
_start:
{
lean_object* v___x_942_; uint8_t v_tag_943_; 
v___x_942_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___closed__0);
v_tag_943_ = 1;
struct lean_results_1 _res = {v___x_942_, v_tag_943_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg___boxed(lean_object* v___y_944_){
_start:
{
lean_object* v_res_945_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
v_res_945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_945_, 0, _res.v0);
}
return v_res_945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0(lean_object* v_00_u03b1_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___boxed(lean_object* v_00_u03b1_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0(v_00_u03b1_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_968_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0(lean_object* v_snd_969_, lean_object* v_ref_970_, lean_object* v_a_x3f_971_){
_start:
{
lean_object* v___x_973_; 
v___x_973_ = lean_io_remove_file(v_snd_969_);
if (lean_ptr_tag(v___x_973_) == 0)
{
lean_object* v_a_974_; uint8_t v_tag_975_; 
lean_dec(v_ref_970_);
v_a_974_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_a_974_);
lean_dec_ref_known(v___x_973_, 1);
v_tag_975_ = 0;
struct lean_results_1 _res = {v_a_974_, v_tag_975_};
return _res;
}
else
{
lean_object* v_a_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_987_; 
v_a_976_ = lean_ctor_get(v___x_973_, 0);
v_isSharedCheck_987_ = !lean_is_exclusive(v___x_973_);
if (v_isSharedCheck_987_ == 0)
{
v___x_978_ = v___x_973_;
v_isShared_979_ = v_isSharedCheck_987_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_a_976_);
lean_dec(v___x_973_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_987_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v___x_980_; lean_object* v___x_982_; 
v___x_980_ = lean_io_error_to_string(v_a_976_);
if (v_isShared_979_ == 0)
{
lean_ctor_set_tag(v___x_978_, 3);
lean_ctor_set(v___x_978_, 0, v___x_980_);
v___x_982_ = v___x_978_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_980_);
v___x_982_ = v_reuseFailAlloc_986_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_983_; lean_object* v___x_984_; uint8_t v_tag_985_; 
v___x_983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
v___x_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_984_, 0, v_ref_970_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0___boxed(lean_object* v_snd_988_, lean_object* v_ref_989_, lean_object* v_a_x3f_990_, lean_object* v___y_991_){
_start:
{
lean_object* v_res_992_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0(v_snd_988_, v_ref_989_, v_a_x3f_990_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v_a_x3f_990_);
lean_dec_ref(v_snd_988_);
return v_res_992_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg(lean_object* v_f_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v_ref_1003_; lean_object* v___x_1004_; 
v_ref_1003_ = lean_ctor_get(v___y_1000_, 2);
v___x_1004_ = lean_io_create_tempfile();
if (lean_ptr_tag(v___x_1004_) == 0)
{
lean_object* v_a_1005_; lean_object* v_fst_1006_; lean_object* v_snd_1007_; lean_object* v_r_1008_; 
v_a_1005_ = lean_ctor_get(v___x_1004_, 0);
lean_inc(v_a_1005_);
lean_dec_ref_known(v___x_1004_, 1);
v_fst_1006_ = lean_ctor_get(v_a_1005_, 0);
lean_inc(v_fst_1006_);
v_snd_1007_ = lean_ctor_get(v_a_1005_, 1);
lean_inc_n(v_snd_1007_, 2);
lean_dec(v_a_1005_);
lean_inc(v___y_1001_);
lean_inc_ref(v___y_1000_);
lean_inc(v___y_999_);
lean_inc_ref(v___y_998_);
lean_inc(v___y_997_);
lean_inc_ref(v___y_996_);
lean_inc(v___y_995_);
lean_inc_ref(v___y_994_);
v_r_1008_ = lean_apply_11(v_f_993_, v_fst_1006_, v_snd_1007_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, lean_box(0));
if (lean_ptr_tag(v_r_1008_) == 0)
{
lean_object* v_a_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1020_; 
v_a_1009_ = lean_ctor_get(v_r_1008_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v_r_1008_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1011_ = v_r_1008_;
v_isShared_1012_ = v_isSharedCheck_1020_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_a_1009_);
lean_dec(v_r_1008_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1020_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v___x_1014_; 
lean_inc(v_a_1009_);
if (v_isShared_1012_ == 0)
{
lean_ctor_set_tag(v___x_1011_, 1);
v___x_1014_ = v___x_1011_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_a_1009_);
v___x_1014_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
lean_object* v___y_1015_; uint8_t v___y_1016_; 
lean_inc(v_ref_1003_);
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0(v_snd_1007_, v_ref_1003_, v___x_1014_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
lean_dec_ref(v___x_1014_);
lean_dec(v_snd_1007_);
if (v___y_1016_ == 0)
{
uint8_t v_tag_1017_; 
lean_dec(v___y_1015_);
v_tag_1017_ = 0;
struct lean_results_1 _res = {v_a_1009_, v_tag_1017_};
return _res;
}
else
{
uint8_t v_tag_1018_; 
lean_dec(v_a_1009_);
v_tag_1018_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1018_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1021_; lean_object* v___x_1022_; lean_object* v___y_1023_; uint8_t v___y_1024_; 
v_a_1021_ = lean_ctor_get(v_r_1008_, 0);
lean_inc(v_a_1021_);
lean_dec_ref_known(v_r_1008_, 1);
v___x_1022_ = lean_box(0);
lean_inc(v_ref_1003_);
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___lam__0(v_snd_1007_, v_ref_1003_, v___x_1022_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
lean_dec(v_snd_1007_);
if (v___y_1024_ == 0)
{
uint8_t v_tag_1025_; 
lean_dec(v___y_1023_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v_a_1021_, v_tag_1025_};
return _res;
}
else
{
uint8_t v_tag_1026_; 
lean_dec(v_a_1021_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_1023_, v_tag_1026_};
return _res;
}
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1038_; 
lean_dec_ref(v_f_993_);
v_a_1027_ = lean_ctor_get(v___x_1004_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1004_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1029_ = v___x_1004_;
v_isShared_1030_ = v_isSharedCheck_1038_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1004_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1038_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1031_; lean_object* v___x_1033_; 
v___x_1031_ = lean_io_error_to_string(v_a_1027_);
if (v_isShared_1030_ == 0)
{
lean_ctor_set_tag(v___x_1029_, 3);
lean_ctor_set(v___x_1029_, 0, v___x_1031_);
v___x_1033_ = v___x_1029_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1031_);
v___x_1033_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; uint8_t v_tag_1036_; 
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
lean_inc(v_ref_1003_);
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v_ref_1003_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v_tag_1036_ = 1;
struct lean_results_1 _res = {v___x_1035_, v_tag_1036_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg___boxed(lean_object* v_f_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg(v_f_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1049_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
return v_res_1049_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1(lean_object* v_00_u03b1_1050_, lean_object* v_f_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
return l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg(v_f_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___boxed(lean_object* v_00_u03b1_1063_, lean_object* v_f_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v_res_1074_; 
{
struct lean_results_1 _res = l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1(v_00_u03b1_1063_, v_f_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__0(uint8_t v___x_1075_, lean_object* v___x_1076_, uint8_t v___x_1077_, lean_object* v___x_1078_, lean_object* v___x_1079_, lean_object* v___x_1080_, lean_object* v_a_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v___y_1091_; uint8_t v___y_1092_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1083_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v___y_1091_ = _res.v0;
v___y_1092_ = _res.v1;
}
if (v___y_1092_ == 0)
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v___x_1093_ = lean_unsigned_to_nat(1024u);
v___x_1094_ = lean_unsigned_to_nat(9u);
v___x_1095_ = lean_unsigned_to_nat(5u);
v___x_1096_ = lean_unsigned_to_nat(8u);
v___x_1097_ = lean_unsigned_to_nat(50u);
v___x_1098_ = lean_unsigned_to_nat(10000u);
v___x_1099_ = lean_unsigned_to_nat(16u);
v___x_1100_ = lean_unsigned_to_nat(1048576u);
v___x_1101_ = lean_box(0);
lean_inc_n(v___x_1076_, 2);
v___x_1102_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_1102_, 0, v___x_1093_);
lean_ctor_set(v___x_1102_, 1, v___x_1094_);
lean_ctor_set(v___x_1102_, 2, v___x_1095_);
lean_ctor_set(v___x_1102_, 3, v___x_1096_);
lean_ctor_set(v___x_1102_, 4, v___x_1096_);
lean_ctor_set(v___x_1102_, 5, v___x_1076_);
lean_ctor_set(v___x_1102_, 6, v___x_1076_);
lean_ctor_set(v___x_1102_, 7, v___x_1097_);
lean_ctor_set(v___x_1102_, 8, v___x_1078_);
lean_ctor_set(v___x_1102_, 9, v___x_1079_);
lean_ctor_set(v___x_1102_, 10, v___x_1093_);
lean_ctor_set(v___x_1102_, 11, v___x_1098_);
lean_ctor_set(v___x_1102_, 12, v___x_1096_);
lean_ctor_set(v___x_1102_, 13, v___x_1099_);
lean_ctor_set(v___x_1102_, 14, v___x_1076_);
lean_ctor_set(v___x_1102_, 15, v___x_1100_);
lean_ctor_set(v___x_1102_, 16, v___x_1080_);
lean_ctor_set(v___x_1102_, 17, v___x_1097_);
lean_ctor_set(v___x_1102_, 18, v___x_1101_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 1, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 2, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 3, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 4, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 5, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 6, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 7, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 8, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 9, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 10, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 11, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 12, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 13, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 14, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 15, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 16, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 17, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 18, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 19, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 20, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 21, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 22, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 23, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 24, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 25, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 26, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 27, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 28, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 29, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 30, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 31, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 32, v___x_1075_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 33, v___x_1077_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*19 + 34, v___x_1077_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_1102_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v___x_1105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1105_, 0, v___y_1091_);
v___x_1106_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_bvDecide___boxed), 12, 2);
lean_closure_set(v___x_1106_, 0, v___x_1105_);
lean_closure_set(v___x_1106_, 1, v_a_1081_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_GrindM_run___redArg(v___x_1106_, v___y_1103_, v___x_1101_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___y_1111_; uint8_t v___y_1112_; 
lean_dec(v___y_1107_);
v___x_1109_ = lean_box(0);
v___x_1110_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1109_, v___y_1083_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v___y_1111_ = _res.v0;
v___y_1112_ = _res.v1;
}
if (v___y_1112_ == 0)
{
uint8_t v_tag_1113_; 
lean_dec(v___y_1111_);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v___x_1110_, v_tag_1113_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1111_, v___y_1112_};
return _res;
}
}
else
{
uint8_t v_tag_1114_; 
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1107_, v_tag_1114_};
return _res;
}
}
else
{
uint8_t v_tag_1115_; 
lean_dec(v___y_1091_);
lean_dec_ref(v_a_1081_);
v_tag_1115_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1115_};
return _res;
}
}
else
{
uint8_t v_tag_1116_; 
lean_dec_ref(v_a_1081_);
lean_dec(v___x_1080_);
lean_dec(v___x_1079_);
lean_dec(v___x_1078_);
lean_dec(v___x_1076_);
v_tag_1116_ = 1;
struct lean_results_1 _res = {v___y_1091_, v_tag_1116_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__0___boxed(lean_object* v___x_1117_, lean_object* v___x_1118_, lean_object* v___x_1119_, lean_object* v___x_1120_, lean_object* v___x_1121_, lean_object* v___x_1122_, lean_object* v_a_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
uint8_t v___x_5221__boxed_1133_; uint8_t v___x_5223__boxed_1134_; lean_object* v_res_1135_; 
v___x_5221__boxed_1133_ = lean_unbox(v___x_1117_);
v___x_5223__boxed_1134_ = lean_unbox(v___x_1119_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__0(v___x_5221__boxed_1133_, v___x_1118_, v___x_5223__boxed_1134_, v___x_1120_, v___x_1121_, v___x_1122_, v_a_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
return v_res_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__1(lean_object* v_a_1136_, lean_object* v_a_1137_, uint8_t v___x_1138_, lean_object* v___x_1139_, uint8_t v___x_1140_, lean_object* v___x_1141_, lean_object* v___x_1142_, lean_object* v___x_1143_, lean_object* v_x_1144_, lean_object* v_lratFile_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v___y_1155_; uint8_t v___y_1156_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_TacticContext_new(v_lratFile_1145_, v_a_1136_, v_a_1137_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___f_1159_; 
v___x_1157_ = lean_box(v___x_1138_);
v___x_1158_ = lean_box(v___x_1140_);
v___f_1159_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__0___boxed), 16, 7);
lean_closure_set(v___f_1159_, 0, v___x_1157_);
lean_closure_set(v___f_1159_, 1, v___x_1139_);
lean_closure_set(v___f_1159_, 2, v___x_1158_);
lean_closure_set(v___f_1159_, 3, v___x_1141_);
lean_closure_set(v___f_1159_, 4, v___x_1142_);
lean_closure_set(v___f_1159_, 5, v___x_1143_);
lean_closure_set(v___f_1159_, 6, v___y_1155_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_1159_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
}
else
{
uint8_t v_tag_1162_; 
lean_dec(v___x_1143_);
lean_dec(v___x_1142_);
lean_dec(v___x_1141_);
lean_dec(v___x_1139_);
v_tag_1162_ = 1;
struct lean_results_1 _res = {v___y_1155_, v_tag_1162_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__1___boxed(lean_object** _args){
lean_object* v_a_1163_ = _args[0];
lean_object* v_a_1164_ = _args[1];
lean_object* v___x_1165_ = _args[2];
lean_object* v___x_1166_ = _args[3];
lean_object* v___x_1167_ = _args[4];
lean_object* v___x_1168_ = _args[5];
lean_object* v___x_1169_ = _args[6];
lean_object* v___x_1170_ = _args[7];
lean_object* v_x_1171_ = _args[8];
lean_object* v_lratFile_1172_ = _args[9];
lean_object* v___y_1173_ = _args[10];
lean_object* v___y_1174_ = _args[11];
lean_object* v___y_1175_ = _args[12];
lean_object* v___y_1176_ = _args[13];
lean_object* v___y_1177_ = _args[14];
lean_object* v___y_1178_ = _args[15];
lean_object* v___y_1179_ = _args[16];
lean_object* v___y_1180_ = _args[17];
lean_object* v___y_1181_ = _args[18];
_start:
{
uint8_t v___x_5328__boxed_1182_; uint8_t v___x_5330__boxed_1183_; lean_object* v_res_1184_; 
v___x_5328__boxed_1182_ = lean_unbox(v___x_1165_);
v___x_5330__boxed_1183_ = lean_unbox(v___x_1167_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__1(v_a_1163_, v_a_1164_, v___x_5328__boxed_1182_, v___x_1166_, v___x_5330__boxed_1183_, v___x_1168_, v___x_1169_, v___x_1170_, v_x_1171_, v_lratFile_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
v_res_1184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1184_, 0, _res.v0);
}
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v_x_1171_);
return v_res_1184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvDecide(lean_object* v_x_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_){
_start:
{
lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1215_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3));
lean_inc(v_x_1205_);
v___x_1216_ = l_Lean_Syntax_isOfKind(v_x_1205_, v___x_1215_);
if (v___x_1216_ == 0)
{
lean_dec(v_x_1205_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1219_ = lean_unsigned_to_nat(1u);
v___x_1220_ = l_Lean_Syntax_getArg(v_x_1205_, v___x_1219_);
v___x_1221_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5));
lean_inc(v___x_1220_);
v___x_1222_ = l_Lean_Syntax_isOfKind(v___x_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
lean_dec(v___x_1220_);
lean_dec(v_x_1205_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_1225_; lean_object* v_types_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v___y_1230_; lean_object* v___y_1231_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v___x_1256_; lean_object* v___x_1257_; uint8_t v___x_1258_; 
v___x_1225_ = lean_unsigned_to_nat(0u);
v___x_1256_ = lean_unsigned_to_nat(2u);
v___x_1257_ = l_Lean_Syntax_getArg(v_x_1205_, v___x_1256_);
lean_dec(v_x_1205_);
v___x_1258_ = l_Lean_Syntax_isNone(v___x_1257_);
if (v___x_1258_ == 0)
{
uint8_t v___x_1259_; 
lean_inc(v___x_1257_);
v___x_1259_ = l_Lean_Syntax_matchesNull(v___x_1257_, v___x_1219_);
if (v___x_1259_ == 0)
{
lean_dec(v___x_1257_);
lean_dec(v___x_1220_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v_types_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; 
v_types_1262_ = l_Lean_Syntax_getArg(v___x_1257_, v___x_1225_);
lean_dec(v___x_1257_);
v___x_1263_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7));
lean_inc(v_types_1262_);
v___x_1264_ = l_Lean_Syntax_isOfKind(v_types_1262_, v___x_1263_);
if (v___x_1264_ == 0)
{
lean_dec(v_types_1262_);
lean_dec(v___x_1220_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1267_, 0, v_types_1262_);
v_types_1227_ = v___x_1267_;
v___y_1228_ = v_a_1206_;
v___y_1229_ = v_a_1207_;
v___y_1230_ = v_a_1208_;
v___y_1231_ = v_a_1209_;
v___y_1232_ = v_a_1210_;
v___y_1233_ = v_a_1211_;
v___y_1234_ = v_a_1212_;
v___y_1235_ = v_a_1213_;
goto v___jp_1226_;
}
}
}
else
{
lean_object* v___x_1268_; 
lean_dec(v___x_1257_);
v___x_1268_ = lean_box(0);
v_types_1227_ = v___x_1268_;
v___y_1228_ = v_a_1206_;
v___y_1229_ = v_a_1207_;
v___y_1230_ = v_a_1208_;
v___y_1231_ = v_a_1209_;
v___y_1232_ = v_a_1210_;
v___y_1233_ = v_a_1211_;
v___y_1234_ = v_a_1212_;
v___y_1235_ = v_a_1213_;
goto v___jp_1226_;
}
v___jp_1226_:
{
lean_object* v___y_1236_; uint8_t v___y_1237_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(v___y_1234_, v___y_1235_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_object* v___x_1238_; uint8_t v___x_1239_; lean_object* v___x_1240_; uint8_t v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; lean_object* v___x_1244_; lean_object* v___y_1245_; uint8_t v___y_1246_; 
lean_dec(v___y_1236_);
v___x_1238_ = lean_unsigned_to_nat(10u);
v___x_1239_ = 0;
v___x_1240_ = lean_unsigned_to_nat(100000u);
v___x_1241_ = 0;
v___x_1242_ = lean_unsigned_to_nat(1000u);
v___x_1243_ = 1;
v___x_1244_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v___x_1244_, 0, v___x_1238_);
lean_ctor_set(v___x_1244_, 1, v___x_1240_);
lean_ctor_set(v___x_1244_, 2, v___x_1242_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 1, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 2, v___x_1239_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 3, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 4, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 5, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 6, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 7, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 8, v___x_1239_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 9, v___x_1239_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 10, v___x_1241_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 11, v___x_1239_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 12, v___x_1239_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 13, v___x_1243_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 14, v___x_1222_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3 + 15, v___x_1222_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(v___x_1220_, v___x_1244_, v___x_1222_, v___y_1228_, v___y_1234_, v___y_1235_);
v___y_1245_ = _res.v0;
v___y_1246_ = _res.v1;
}
if (v___y_1246_ == 0)
{
lean_object* v___y_1247_; uint8_t v___y_1248_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(v_types_1227_, v___y_1245_, v___y_1234_, v___y_1235_);
v___y_1247_ = _res.v0;
v___y_1248_ = _res.v1;
}
if (v___y_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___f_1251_; 
v___x_1249_ = lean_box(v___x_1239_);
v___x_1250_ = lean_box(v___x_1222_);
v___f_1251_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___lam__1___boxed), 19, 8);
lean_closure_set(v___f_1251_, 0, v___y_1245_);
lean_closure_set(v___f_1251_, 1, v___y_1247_);
lean_closure_set(v___f_1251_, 2, v___x_1249_);
lean_closure_set(v___f_1251_, 3, v___x_1242_);
lean_closure_set(v___f_1251_, 4, v___x_1250_);
lean_closure_set(v___f_1251_, 5, v___x_1225_);
lean_closure_set(v___f_1251_, 6, v___x_1240_);
lean_closure_set(v___f_1251_, 7, v___x_1238_);
return l_IO_FS_withTempFile___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__1___redArg(v___f_1251_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
}
else
{
uint8_t v_tag_1254_; 
lean_dec(v___y_1245_);
v_tag_1254_ = 1;
struct lean_results_1 _res = {v___y_1247_, v_tag_1254_};
return _res;
}
}
else
{
uint8_t v_tag_1255_; 
lean_dec(v_types_1227_);
v_tag_1255_ = 1;
struct lean_results_1 _res = {v___y_1245_, v_tag_1255_};
return _res;
}
}
else
{
lean_dec(v_types_1227_);
lean_dec(v___x_1220_);
struct lean_results_1 _res = {v___y_1236_, v___y_1237_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvDecide___boxed(lean_object* v_x_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v_res_1279_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvDecide(v_x_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_);
v_res_1279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1279_, 0, _res.v0);
}
lean_dec(v_a_1277_);
lean_dec_ref(v_a_1276_);
lean_dec(v_a_1275_);
lean_dec_ref(v_a_1274_);
lean_dec(v_a_1273_);
lean_dec_ref(v_a_1272_);
lean_dec(v_a_1271_);
lean_dec_ref(v_a_1270_);
return v_res_1279_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1(){
_start:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1289_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1290_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__3));
v___x_1291_ = ((lean_object*)(l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__2));
v___x_1292_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1289_, v___x_1290_, v___x_1291_, v___x_1292_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___boxed(lean_object* v_a_1295_){
_start:
{
lean_object* v_res_1296_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1();
v_res_1296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1296_, 0, _res.v0);
}
return v_res_1296_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1302_; 
v___x_1302_ = l_Array_mkArray0___redArg();
return v___x_1302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0(uint8_t v___x_1304_, lean_object* v___x_1305_, lean_object* v___x_1306_, lean_object* v___x_1307_, lean_object* v_a_1308_, lean_object* v_final_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v_ref_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v_tag_1330_; 
v_ref_1315_ = lean_ctor_get(v___y_1312_, 2);
v___x_1316_ = l_Lean_SourceInfo_fromRef(v_ref_1315_, v___x_1304_);
v___x_1317_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0));
lean_inc_ref(v___x_1307_);
lean_inc_ref(v___x_1306_);
lean_inc_ref(v___x_1305_);
v___x_1318_ = l_Lean_Name_mkStr4(v___x_1305_, v___x_1306_, v___x_1307_, v___x_1317_);
v___x_1319_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__1));
v___x_1320_ = l_Lean_Name_mkStr4(v___x_1305_, v___x_1306_, v___x_1307_, v___x_1319_);
v___x_1321_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3));
v___x_1322_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4, &l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4);
v___x_1323_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__5));
v___x_1324_ = lean_array_push(v_a_1308_, v_final_1309_);
v___x_1325_ = l_Lean_Syntax_SepArray_ofElems(v___x_1323_, v___x_1324_);
lean_dec_ref(v___x_1324_);
v___x_1326_ = l_Array_append___redArg(v___x_1322_, v___x_1325_);
lean_dec_ref(v___x_1325_);
lean_inc_n(v___x_1316_, 2);
v___x_1327_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1316_);
lean_ctor_set(v___x_1327_, 1, v___x_1321_);
lean_ctor_set(v___x_1327_, 2, v___x_1326_);
v___x_1328_ = l_Lean_Syntax_node1(v___x_1316_, v___x_1320_, v___x_1327_);
v___x_1329_ = l_Lean_Syntax_node1(v___x_1316_, v___x_1318_, v___x_1328_);
v_tag_1330_ = 0;
struct lean_results_1 _res = {v___x_1329_, v_tag_1330_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___boxed(lean_object* v___x_1331_, lean_object* v___x_1332_, lean_object* v___x_1333_, lean_object* v___x_1334_, lean_object* v_a_1335_, lean_object* v_final_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_){
_start:
{
uint8_t v___x_47602__boxed_1342_; lean_object* v_res_1343_; 
v___x_47602__boxed_1342_ = lean_unbox(v___x_1331_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0(v___x_47602__boxed_1342_, v___x_1332_, v___x_1333_, v___x_1334_, v_a_1335_, v_final_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v_res_1343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1343_, 0, _res.v0);
}
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
return v_res_1343_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__14(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__5));
v___x_1380_ = l_String_toRawSubstring_x27(v___x_1379_);
return v___x_1380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg(size_t v_sz_1437_, size_t v_i_1438_, lean_object* v_bs_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_){
_start:
{
uint8_t v___x_1445_; 
v___x_1445_ = lean_usize_dec_lt(v_i_1438_, v_sz_1437_);
if (v___x_1445_ == 0)
{
uint8_t v_tag_1446_; 
v_tag_1446_ = 0;
struct lean_results_1 _res = {v_bs_1439_, v_tag_1446_};
return _res;
}
else
{
lean_object* v_v_1447_; lean_object* v_hyp_1448_; lean_object* v_tacticProof_1449_; lean_object* v_type_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1510_; 
v_v_1447_ = lean_array_uget_borrowed(v_bs_1439_, v_i_1438_);
v_hyp_1448_ = lean_ctor_get(v_v_1447_, 0);
lean_inc_ref(v_hyp_1448_);
v_tacticProof_1449_ = lean_ctor_get(v_v_1447_, 1);
lean_inc_ref(v_tacticProof_1449_);
v_type_1450_ = lean_ctor_get(v_hyp_1448_, 1);
v_isSharedCheck_1510_ = !lean_is_exclusive(v_hyp_1448_);
if (v_isSharedCheck_1510_ == 0)
{
lean_object* v_unused_1511_; lean_object* v_unused_1512_; lean_object* v_unused_1513_; 
v_unused_1511_ = lean_ctor_get(v_hyp_1448_, 3);
lean_dec(v_unused_1511_);
v_unused_1512_ = lean_ctor_get(v_hyp_1448_, 2);
lean_dec(v_unused_1512_);
v_unused_1513_ = lean_ctor_get(v_hyp_1448_, 0);
lean_dec(v_unused_1513_);
v___x_1452_ = v_hyp_1448_;
v_isShared_1453_ = v_isSharedCheck_1510_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_type_1450_);
lean_dec(v_hyp_1448_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1510_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v___x_1454_; lean_object* v_bs_x27_1455_; lean_object* v___x_1456_; lean_object* v___y_1457_; uint8_t v___y_1458_; 
v___x_1454_ = lean_unsigned_to_nat(0u);
v_bs_x27_1455_ = lean_array_uset(v_bs_1439_, v_i_1438_, v___x_1454_);
v___x_1456_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_type_1450_, v___x_1456_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1457_ = _res.v0;
v___y_1458_ = _res.v1;
}
if (v___y_1458_ == 0)
{
lean_object* v___x_1459_; 
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
v___x_1459_ = lean_apply_5(v_tacticProof_1449_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1459_) == 0)
{
lean_object* v_toCold_1460_; lean_object* v_a_1461_; lean_object* v_ref_1462_; lean_object* v_quotContext_1463_; lean_object* v_currMacroScope_1464_; uint8_t v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1484_; 
v_toCold_1460_ = lean_ctor_get(v___y_1442_, 0);
v_a_1461_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_a_1461_);
lean_dec_ref_known(v___x_1459_, 1);
v_ref_1462_ = lean_ctor_get(v___y_1442_, 2);
v_quotContext_1463_ = lean_ctor_get(v_toCold_1460_, 8);
v_currMacroScope_1464_ = lean_ctor_get(v_toCold_1460_, 9);
v___x_1465_ = 0;
v___x_1466_ = l_Lean_SourceInfo_fromRef(v_ref_1462_, v___x_1465_);
v___x_1467_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__1));
v___x_1468_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__2));
lean_inc_n(v___x_1466_, 4);
v___x_1469_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1466_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__5));
v___x_1471_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3));
v___x_1472_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4, &l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4);
v___x_1473_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1466_);
lean_ctor_set(v___x_1473_, 1, v___x_1471_);
lean_ctor_set(v___x_1473_, 2, v___x_1472_);
lean_inc_ref(v___x_1473_);
v___x_1474_ = l_Lean_Syntax_node1(v___x_1466_, v___x_1470_, v___x_1473_);
v___x_1475_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__7));
v___x_1476_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__9));
v___x_1477_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__11));
v___x_1478_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__13));
v___x_1479_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__14, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__14_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__14);
v___x_1480_ = lean_box(0);
lean_inc(v_currMacroScope_1464_);
lean_inc(v_quotContext_1463_);
v___x_1481_ = l_Lean_addMacroScope(v_quotContext_1463_, v___x_1480_, v_currMacroScope_1464_);
v___x_1482_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__28));
if (v_isShared_1453_ == 0)
{
lean_ctor_set_tag(v___x_1452_, 3);
lean_ctor_set(v___x_1452_, 3, v___x_1482_);
lean_ctor_set(v___x_1452_, 2, v___x_1481_);
lean_ctor_set(v___x_1452_, 1, v___x_1479_);
lean_ctor_set(v___x_1452_, 0, v___x_1466_);
v___x_1484_ = v___x_1452_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v___x_1466_);
lean_ctor_set(v_reuseFailAlloc_1506_, 1, v___x_1479_);
lean_ctor_set(v_reuseFailAlloc_1506_, 2, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1506_, 3, v___x_1482_);
v___x_1484_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; size_t v___x_1501_; size_t v___x_1502_; lean_object* v___x_1503_; 
lean_inc_n(v___x_1466_, 10);
v___x_1485_ = l_Lean_Syntax_node1(v___x_1466_, v___x_1478_, v___x_1484_);
v___x_1486_ = l_Lean_Syntax_node1(v___x_1466_, v___x_1477_, v___x_1485_);
v___x_1487_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__30));
v___x_1488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__31));
v___x_1489_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1466_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
v___x_1490_ = l_Lean_Syntax_node2(v___x_1466_, v___x_1487_, v___x_1489_, v___y_1457_);
v___x_1491_ = l_Lean_Syntax_node1(v___x_1466_, v___x_1471_, v___x_1490_);
v___x_1492_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__32));
v___x_1493_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1493_, 0, v___x_1466_);
lean_ctor_set(v___x_1493_, 1, v___x_1492_);
v___x_1494_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__34));
v___x_1495_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___closed__35));
v___x_1496_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1466_);
lean_ctor_set(v___x_1496_, 1, v___x_1495_);
v___x_1497_ = l_Lean_Syntax_node2(v___x_1466_, v___x_1494_, v___x_1496_, v_a_1461_);
v___x_1498_ = l_Lean_Syntax_node5(v___x_1466_, v___x_1476_, v___x_1486_, v___x_1473_, v___x_1491_, v___x_1493_, v___x_1497_);
v___x_1499_ = l_Lean_Syntax_node1(v___x_1466_, v___x_1475_, v___x_1498_);
v___x_1500_ = l_Lean_Syntax_node3(v___x_1466_, v___x_1467_, v___x_1469_, v___x_1474_, v___x_1499_);
v___x_1501_ = ((size_t)1ULL);
v___x_1502_ = lean_usize_add(v_i_1438_, v___x_1501_);
v___x_1503_ = lean_array_uset(v_bs_x27_1455_, v_i_1438_, v___x_1500_);
v_i_1438_ = v___x_1502_;
v_bs_1439_ = v___x_1503_;
goto _start;
}
}
else
{
lean_object* v_a_1507_; uint8_t v_tag_1508_; 
lean_dec(v___y_1457_);
lean_dec_ref(v_bs_x27_1455_);
lean_del_object(v___x_1452_);
v_a_1507_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_a_1507_);
lean_dec_ref_known(v___x_1459_, 1);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v_a_1507_, v_tag_1508_};
return _res;
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec_ref(v_bs_x27_1455_);
lean_del_object(v___x_1452_);
lean_dec_ref(v_tacticProof_1449_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1457_, v_tag_1509_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg___boxed(lean_object* v_sz_1514_, lean_object* v_i_1515_, lean_object* v_bs_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
size_t v_sz_boxed_1522_; size_t v_i_boxed_1523_; lean_object* v_res_1524_; 
v_sz_boxed_1522_ = lean_unbox_usize(v_sz_1514_);
lean_dec(v_sz_1514_);
v_i_boxed_1523_ = lean_unbox_usize(v_i_1515_);
lean_dec(v_i_1515_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg(v_sz_boxed_1522_, v_i_boxed_1523_, v_bs_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_);
v_res_1524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1524_, 0, _res.v0);
}
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
return v_res_1524_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0(size_t v_sz_1525_, size_t v_i_1526_, lean_object* v_bs_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___redArg(v_sz_1525_, v_i_1526_, v_bs_1527_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___boxed(lean_object* v_sz_1540_, lean_object* v_i_1541_, lean_object* v_bs_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
size_t v_sz_boxed_1553_; size_t v_i_boxed_1554_; lean_object* v_res_1555_; 
v_sz_boxed_1553_ = lean_unbox_usize(v_sz_1540_);
lean_dec(v_sz_1540_);
v_i_boxed_1554_ = lean_unbox_usize(v_i_1541_);
lean_dec(v_i_1541_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0(v_sz_boxed_1553_, v_i_boxed_1554_, v_bs_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
return v_res_1555_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1(lean_object* v___x_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, uint8_t v___x_1567_, lean_object* v___x_1568_, lean_object* v___x_1569_, lean_object* v___x_1570_, lean_object* v___x_1571_, lean_object* v_tk_1572_, lean_object* v_typesStx_1573_, lean_object* v___x_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_){
_start:
{
lean_object* v___y_1585_; uint8_t v___y_1586_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace(v___x_1564_, v_a_1565_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
v___y_1585_ = _res.v0;
v___y_1586_ = _res.v1;
}
if (v___y_1586_ == 0)
{
lean_object* v_lemmas_1587_; lean_object* v_action_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1701_; 
v_lemmas_1587_ = lean_ctor_get(v___y_1585_, 0);
v_action_1588_ = lean_ctor_get(v___y_1585_, 1);
v_isSharedCheck_1701_ = !lean_is_exclusive(v___y_1585_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1590_ = v___y_1585_;
v_isShared_1591_ = v_isSharedCheck_1701_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_action_1588_);
lean_inc(v_lemmas_1587_);
lean_dec(v___y_1585_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1701_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
size_t v_sz_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___y_1596_; uint8_t v___y_1597_; 
v_sz_1592_ = lean_array_size(v_lemmas_1587_);
v___x_1593_ = lean_box_usize(v_sz_1592_);
v___x_1594_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed__const__1));
v___x_1595_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBvTraceTactic_spec__0___boxed), 13, 3);
lean_closure_set(v___x_1595_, 0, v___x_1593_);
lean_closure_set(v___x_1595_, 1, v___x_1594_);
lean_closure_set(v___x_1595_, 2, v_lemmas_1587_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_BVDecide_BVTrace_evalBvTrace_spec__1___redArg(v_a_1566_, v___x_1595_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
v___y_1596_ = _res.v0;
v___y_1597_ = _res.v1;
}
if (v___y_1597_ == 0)
{
if (!lean_is_scalar(v_action_1588_))
{
lean_object* v_path_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1668_; 
v_path_1629_ = lean_ctor_get(v_action_1588_, 0);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_action_1588_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1631_ = v_action_1588_;
v_isShared_1632_ = v_isSharedCheck_1668_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_path_1629_);
lean_dec(v_action_1588_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1668_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
lean_object* v_ref_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1639_; 
v_ref_1633_ = lean_ctor_get(v___y_1582_, 2);
v___x_1634_ = l_Lean_SourceInfo_fromRef(v_ref_1633_, v___x_1567_);
v___x_1635_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__3));
lean_inc_ref(v___x_1570_);
lean_inc_ref(v___x_1569_);
lean_inc_ref(v___x_1568_);
v___x_1636_ = l_Lean_Name_mkStr4(v___x_1568_, v___x_1569_, v___x_1570_, v___x_1635_);
v___x_1637_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__4));
lean_inc(v___x_1634_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set_tag(v___x_1590_, 2);
lean_ctor_set(v___x_1590_, 1, v___x_1637_);
lean_ctor_set(v___x_1590_, 0, v___x_1634_);
v___x_1639_ = v___x_1590_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v___x_1637_);
v___x_1639_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___y_1643_; 
v___x_1640_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3));
v___x_1641_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4, &l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4);
if (lean_obj_tag(v_typesStx_1573_) == 1)
{
lean_object* v_val_1664_; lean_object* v___x_1665_; 
v_val_1664_ = lean_ctor_get(v_typesStx_1573_, 0);
lean_inc(v_val_1664_);
lean_dec_ref_known(v_typesStx_1573_, 1);
v___x_1665_ = l_Array_mkArray1___redArg(v_val_1664_);
v___y_1643_ = v___x_1665_;
goto v___jp_1642_;
}
else
{
lean_object* v___x_1666_; 
lean_dec(v_typesStx_1573_);
v___x_1666_ = lean_mk_empty_array_with_capacity(v___x_1574_);
v___y_1643_ = v___x_1666_;
goto v___jp_1642_;
}
v___jp_1642_:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___y_1649_; uint8_t v___y_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1657_; 
v___x_1644_ = l_Array_append___redArg(v___x_1641_, v___y_1643_);
lean_dec_ref(v___y_1643_);
lean_inc(v___x_1634_);
v___x_1645_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1634_);
lean_ctor_set(v___x_1645_, 1, v___x_1640_);
lean_ctor_set(v___x_1645_, 2, v___x_1644_);
v___x_1646_ = lean_box(2);
v___x_1647_ = l_Lean_Syntax_mkStrLit(v_path_1629_, v___x_1646_);
v___x_1648_ = l_Lean_Syntax_node4(v___x_1634_, v___x_1636_, v___x_1639_, v___x_1571_, v___x_1645_, v___x_1647_);
lean_inc_ref(v___x_1570_);
lean_inc_ref(v___x_1569_);
lean_inc_ref(v___x_1568_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0(v___x_1567_, v___x_1568_, v___x_1569_, v___x_1570_, v___y_1596_, v___x_1648_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
v___x_1651_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0));
v___x_1652_ = l_Lean_Name_mkStr4(v___x_1568_, v___x_1569_, v___x_1570_, v___x_1651_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1652_);
lean_ctor_set(v___x_1653_, 1, v___y_1649_);
v___x_1654_ = lean_box(0);
v___x_1655_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1653_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
lean_ctor_set(v___x_1655_, 2, v___x_1654_);
lean_ctor_set(v___x_1655_, 3, v___x_1654_);
lean_ctor_set(v___x_1655_, 4, v___x_1654_);
lean_ctor_set(v___x_1655_, 5, v___x_1654_);
lean_inc(v_ref_1633_);
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 0, v_ref_1633_);
v___x_1657_ = v___x_1631_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_ref_1633_);
v___x_1657_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1658_; uint8_t v___x_1659_; lean_object* v___x_1660_; 
v___x_1658_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2));
v___x_1659_ = 4;
v___x_1660_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_1572_, v___x_1655_, v___x_1657_, v___x_1658_, v___x_1654_, v___x_1659_, v___x_1660_, v___y_1582_, v___y_1583_);
}
}
}
}
}
else
switch(lean_unbox(v_action_1588_))
{
case 0:
{
lean_object* v_ref_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1604_; 
v_ref_1598_ = lean_ctor_get(v___y_1582_, 2);
v___x_1599_ = l_Lean_SourceInfo_fromRef(v_ref_1598_, v___x_1567_);
v___x_1600_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__0));
lean_inc_ref(v___x_1570_);
lean_inc_ref(v___x_1569_);
lean_inc_ref(v___x_1568_);
v___x_1601_ = l_Lean_Name_mkStr4(v___x_1568_, v___x_1569_, v___x_1570_, v___x_1600_);
v___x_1602_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__1));
lean_inc(v___x_1599_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set_tag(v___x_1590_, 2);
lean_ctor_set(v___x_1590_, 1, v___x_1602_);
lean_ctor_set(v___x_1590_, 0, v___x_1599_);
v___x_1604_ = v___x_1590_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1599_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___y_1608_; 
v___x_1605_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3));
v___x_1606_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4, &l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4);
if (lean_obj_tag(v_typesStx_1573_) == 1)
{
lean_object* v_val_1625_; lean_object* v___x_1626_; 
v_val_1625_ = lean_ctor_get(v_typesStx_1573_, 0);
lean_inc(v_val_1625_);
lean_dec_ref_known(v_typesStx_1573_, 1);
v___x_1626_ = l_Array_mkArray1___redArg(v_val_1625_);
v___y_1608_ = v___x_1626_;
goto v___jp_1607_;
}
else
{
lean_object* v___x_1627_; 
lean_dec(v_typesStx_1573_);
v___x_1627_ = lean_mk_empty_array_with_capacity(v___x_1574_);
v___y_1608_ = v___x_1627_;
goto v___jp_1607_;
}
v___jp_1607_:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___y_1612_; uint8_t v___y_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; lean_object* v___x_1622_; 
v___x_1609_ = l_Array_append___redArg(v___x_1606_, v___y_1608_);
lean_dec_ref(v___y_1608_);
lean_inc(v___x_1599_);
v___x_1610_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1599_);
lean_ctor_set(v___x_1610_, 1, v___x_1605_);
lean_ctor_set(v___x_1610_, 2, v___x_1609_);
v___x_1611_ = l_Lean_Syntax_node3(v___x_1599_, v___x_1601_, v___x_1604_, v___x_1571_, v___x_1610_);
lean_inc_ref(v___x_1570_);
lean_inc_ref(v___x_1569_);
lean_inc_ref(v___x_1568_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0(v___x_1567_, v___x_1568_, v___x_1569_, v___x_1570_, v___y_1596_, v___x_1611_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
v___y_1612_ = _res.v0;
v___y_1613_ = _res.v1;
}
v___x_1614_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0));
v___x_1615_ = l_Lean_Name_mkStr4(v___x_1568_, v___x_1569_, v___x_1570_, v___x_1614_);
v___x_1616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1616_, 0, v___x_1615_);
lean_ctor_set(v___x_1616_, 1, v___y_1612_);
v___x_1617_ = lean_box(0);
v___x_1618_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1616_);
lean_ctor_set(v___x_1618_, 1, v___x_1617_);
lean_ctor_set(v___x_1618_, 2, v___x_1617_);
lean_ctor_set(v___x_1618_, 3, v___x_1617_);
lean_ctor_set(v___x_1618_, 4, v___x_1617_);
lean_ctor_set(v___x_1618_, 5, v___x_1617_);
lean_inc(v_ref_1598_);
v___x_1619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1619_, 0, v_ref_1598_);
v___x_1620_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2));
v___x_1621_ = 4;
v___x_1622_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_1572_, v___x_1618_, v___x_1619_, v___x_1620_, v___x_1617_, v___x_1621_, v___x_1622_, v___y_1582_, v___y_1583_);
}
}
}
case 2:
{
lean_object* v_ref_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1675_; 
v_ref_1669_ = lean_ctor_get(v___y_1582_, 2);
v___x_1670_ = l_Lean_SourceInfo_fromRef(v_ref_1669_, v___x_1567_);
v___x_1671_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__2));
lean_inc_ref(v___x_1570_);
lean_inc_ref(v___x_1569_);
lean_inc_ref(v___x_1568_);
v___x_1672_ = l_Lean_Name_mkStr4(v___x_1568_, v___x_1569_, v___x_1570_, v___x_1671_);
v___x_1673_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__5));
lean_inc(v___x_1670_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set_tag(v___x_1590_, 2);
lean_ctor_set(v___x_1590_, 1, v___x_1673_);
lean_ctor_set(v___x_1590_, 0, v___x_1670_);
v___x_1675_ = v___x_1590_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v___x_1670_);
lean_ctor_set(v_reuseFailAlloc_1699_, 1, v___x_1673_);
v___x_1675_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___y_1679_; 
v___x_1676_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3));
v___x_1677_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4, &l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4);
if (lean_obj_tag(v_typesStx_1573_) == 1)
{
lean_object* v_val_1696_; lean_object* v___x_1697_; 
v_val_1696_ = lean_ctor_get(v_typesStx_1573_, 0);
lean_inc(v_val_1696_);
lean_dec_ref_known(v_typesStx_1573_, 1);
v___x_1697_ = l_Array_mkArray1___redArg(v_val_1696_);
v___y_1679_ = v___x_1697_;
goto v___jp_1678_;
}
else
{
lean_object* v___x_1698_; 
lean_dec(v_typesStx_1573_);
v___x_1698_ = lean_mk_empty_array_with_capacity(v___x_1574_);
v___y_1679_ = v___x_1698_;
goto v___jp_1678_;
}
v___jp_1678_:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___y_1683_; uint8_t v___y_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; uint8_t v___x_1692_; lean_object* v___x_1693_; 
v___x_1680_ = l_Array_append___redArg(v___x_1677_, v___y_1679_);
lean_dec_ref(v___y_1679_);
lean_inc(v___x_1670_);
v___x_1681_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1670_);
lean_ctor_set(v___x_1681_, 1, v___x_1676_);
lean_ctor_set(v___x_1681_, 2, v___x_1680_);
v___x_1682_ = l_Lean_Syntax_node3(v___x_1670_, v___x_1672_, v___x_1675_, v___x_1571_, v___x_1681_);
lean_inc_ref(v___x_1570_);
lean_inc_ref(v___x_1569_);
lean_inc_ref(v___x_1568_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0(v___x_1567_, v___x_1568_, v___x_1569_, v___x_1570_, v___y_1596_, v___x_1682_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
v___y_1683_ = _res.v0;
v___y_1684_ = _res.v1;
}
v___x_1685_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__0));
v___x_1686_ = l_Lean_Name_mkStr4(v___x_1568_, v___x_1569_, v___x_1570_, v___x_1685_);
v___x_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1686_);
lean_ctor_set(v___x_1687_, 1, v___y_1683_);
v___x_1688_ = lean_box(0);
v___x_1689_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1687_);
lean_ctor_set(v___x_1689_, 1, v___x_1688_);
lean_ctor_set(v___x_1689_, 2, v___x_1688_);
lean_ctor_set(v___x_1689_, 3, v___x_1688_);
lean_ctor_set(v___x_1689_, 4, v___x_1688_);
lean_ctor_set(v___x_1689_, 5, v___x_1688_);
lean_inc(v_ref_1669_);
v___x_1690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1690_, 0, v_ref_1669_);
v___x_1691_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2));
v___x_1692_ = 4;
v___x_1693_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_1572_, v___x_1689_, v___x_1690_, v___x_1691_, v___x_1688_, v___x_1692_, v___x_1693_, v___y_1582_, v___y_1583_);
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1700_; 
lean_del_object(v___x_1590_);
lean_dec(v_action_1588_);
lean_dec(v_typesStx_1573_);
lean_dec(v_tk_1572_);
lean_dec(v___x_1571_);
lean_dec_ref(v___x_1570_);
lean_dec_ref(v___x_1569_);
lean_dec_ref(v___x_1568_);
v_tag_1700_ = 1;
struct lean_results_1 _res = {v___y_1596_, v_tag_1700_};
return _res;
}
}
}
else
{
uint8_t v_tag_1702_; 
lean_dec(v_typesStx_1573_);
lean_dec(v_tk_1572_);
lean_dec(v___x_1571_);
lean_dec_ref(v___x_1570_);
lean_dec_ref(v___x_1569_);
lean_dec_ref(v___x_1568_);
lean_dec(v_a_1566_);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v___y_1585_, v_tag_1702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed(lean_object** _args){
lean_object* v___x_1703_ = _args[0];
lean_object* v_a_1704_ = _args[1];
lean_object* v_a_1705_ = _args[2];
lean_object* v___x_1706_ = _args[3];
lean_object* v___x_1707_ = _args[4];
lean_object* v___x_1708_ = _args[5];
lean_object* v___x_1709_ = _args[6];
lean_object* v___x_1710_ = _args[7];
lean_object* v_tk_1711_ = _args[8];
lean_object* v_typesStx_1712_ = _args[9];
lean_object* v___x_1713_ = _args[10];
lean_object* v___y_1714_ = _args[11];
lean_object* v___y_1715_ = _args[12];
lean_object* v___y_1716_ = _args[13];
lean_object* v___y_1717_ = _args[14];
lean_object* v___y_1718_ = _args[15];
lean_object* v___y_1719_ = _args[16];
lean_object* v___y_1720_ = _args[17];
lean_object* v___y_1721_ = _args[18];
lean_object* v___y_1722_ = _args[19];
lean_object* v___y_1723_ = _args[20];
_start:
{
uint8_t v___x_48187__boxed_1724_; lean_object* v_res_1725_; 
v___x_48187__boxed_1724_ = lean_unbox(v___x_1706_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1(v___x_1703_, v_a_1704_, v_a_1705_, v___x_48187__boxed_1724_, v___x_1707_, v___x_1708_, v___x_1709_, v___x_1710_, v_tk_1711_, v_typesStx_1712_, v___x_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec(v___x_1713_);
return v_res_1725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic(lean_object* v_x_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_){
_start:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; uint8_t v___x_1746_; 
v___x_1742_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0));
v___x_1743_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1));
v___x_1744_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1));
v___x_1745_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1));
lean_inc(v_x_1732_);
v___x_1746_ = l_Lean_Syntax_isOfKind(v_x_1732_, v___x_1745_);
if (v___x_1746_ == 0)
{
lean_dec(v_x_1732_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; uint8_t v___x_1752_; 
v___x_1749_ = lean_unsigned_to_nat(1u);
v___x_1750_ = l_Lean_Syntax_getArg(v_x_1732_, v___x_1749_);
v___x_1751_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5));
lean_inc(v___x_1750_);
v___x_1752_ = l_Lean_Syntax_isOfKind(v___x_1750_, v___x_1751_);
if (v___x_1752_ == 0)
{
lean_dec(v___x_1750_);
lean_dec(v_x_1732_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_1755_; lean_object* v_tk_1756_; lean_object* v_typesStx_1758_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint8_t v___x_1808_; 
v___x_1755_ = lean_unsigned_to_nat(0u);
v_tk_1756_ = l_Lean_Syntax_getArg(v_x_1732_, v___x_1755_);
v___x_1806_ = lean_unsigned_to_nat(2u);
v___x_1807_ = l_Lean_Syntax_getArg(v_x_1732_, v___x_1806_);
lean_dec(v_x_1732_);
v___x_1808_ = l_Lean_Syntax_isNone(v___x_1807_);
if (v___x_1808_ == 0)
{
uint8_t v___x_1809_; 
lean_inc(v___x_1807_);
v___x_1809_ = l_Lean_Syntax_matchesNull(v___x_1807_, v___x_1749_);
if (v___x_1809_ == 0)
{
lean_dec(v___x_1807_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v_typesStx_1812_; lean_object* v___x_1813_; uint8_t v___x_1814_; 
v_typesStx_1812_ = l_Lean_Syntax_getArg(v___x_1807_, v___x_1755_);
lean_dec(v___x_1807_);
v___x_1813_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7));
lean_inc(v_typesStx_1812_);
v___x_1814_ = l_Lean_Syntax_isOfKind(v_typesStx_1812_, v___x_1813_);
if (v___x_1814_ == 0)
{
lean_dec(v_typesStx_1812_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_1817_; 
v___x_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1817_, 0, v_typesStx_1812_);
v_typesStx_1758_ = v___x_1817_;
v___y_1759_ = v_a_1733_;
v___y_1760_ = v_a_1734_;
v___y_1761_ = v_a_1735_;
v___y_1762_ = v_a_1736_;
v___y_1763_ = v_a_1737_;
v___y_1764_ = v_a_1738_;
v___y_1765_ = v_a_1739_;
v___y_1766_ = v_a_1740_;
goto v___jp_1757_;
}
}
}
else
{
lean_object* v___x_1818_; 
lean_dec(v___x_1807_);
v___x_1818_ = lean_box(0);
v_typesStx_1758_ = v___x_1818_;
v___y_1759_ = v_a_1733_;
v___y_1760_ = v_a_1734_;
v___y_1761_ = v_a_1735_;
v___y_1762_ = v_a_1736_;
v___y_1763_ = v_a_1737_;
v___y_1764_ = v_a_1738_;
v___y_1765_ = v_a_1739_;
v___y_1766_ = v_a_1740_;
goto v___jp_1757_;
}
v___jp_1757_:
{
lean_object* v___y_1767_; uint8_t v___y_1768_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(v___y_1765_, v___y_1766_);
v___y_1767_ = _res.v0;
v___y_1768_ = _res.v1;
}
if (v___y_1768_ == 0)
{
lean_object* v___x_1769_; uint8_t v___x_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; lean_object* v___x_1775_; lean_object* v___y_1776_; uint8_t v___y_1777_; 
lean_dec(v___y_1767_);
v___x_1769_ = lean_unsigned_to_nat(10u);
v___x_1770_ = 0;
v___x_1771_ = lean_unsigned_to_nat(100000u);
v___x_1772_ = 0;
v___x_1773_ = lean_unsigned_to_nat(1000u);
v___x_1774_ = 1;
v___x_1775_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v___x_1775_, 0, v___x_1769_);
lean_ctor_set(v___x_1775_, 1, v___x_1771_);
lean_ctor_set(v___x_1775_, 2, v___x_1773_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 1, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 2, v___x_1770_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 3, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 4, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 5, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 6, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 7, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 8, v___x_1770_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 9, v___x_1770_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 10, v___x_1772_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 11, v___x_1770_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 12, v___x_1770_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 13, v___x_1774_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 14, v___x_1752_);
lean_ctor_set_uint8(v___x_1775_, sizeof(void*)*3 + 15, v___x_1752_);
lean_inc(v___x_1750_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(v___x_1750_, v___x_1775_, v___x_1752_, v___y_1759_, v___y_1765_, v___y_1766_);
v___y_1776_ = _res.v0;
v___y_1777_ = _res.v1;
}
if (v___y_1777_ == 0)
{
lean_object* v___y_1778_; uint8_t v___y_1779_; 
lean_inc(v_typesStx_1758_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(v_typesStx_1758_, v___y_1776_, v___y_1765_, v___y_1766_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
lean_object* v___y_1780_; uint8_t v___y_1781_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVTrace_mkContext(v___y_1776_, v___y_1778_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
if (v___y_1781_ == 0)
{
lean_object* v___y_1782_; uint8_t v___y_1783_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1760_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
v___y_1782_ = _res.v0;
v___y_1783_ = _res.v1;
}
if (v___y_1783_ == 0)
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___y_1794_; uint8_t v___y_1795_; 
v___x_1784_ = lean_unsigned_to_nat(1024u);
v___x_1785_ = lean_unsigned_to_nat(9u);
v___x_1786_ = lean_unsigned_to_nat(5u);
v___x_1787_ = lean_unsigned_to_nat(8u);
v___x_1788_ = lean_unsigned_to_nat(50u);
v___x_1789_ = lean_unsigned_to_nat(10000u);
v___x_1790_ = lean_unsigned_to_nat(16u);
v___x_1791_ = lean_unsigned_to_nat(1048576u);
v___x_1792_ = lean_box(0);
v___x_1793_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_1793_, 0, v___x_1784_);
lean_ctor_set(v___x_1793_, 1, v___x_1785_);
lean_ctor_set(v___x_1793_, 2, v___x_1786_);
lean_ctor_set(v___x_1793_, 3, v___x_1787_);
lean_ctor_set(v___x_1793_, 4, v___x_1787_);
lean_ctor_set(v___x_1793_, 5, v___x_1773_);
lean_ctor_set(v___x_1793_, 6, v___x_1773_);
lean_ctor_set(v___x_1793_, 7, v___x_1788_);
lean_ctor_set(v___x_1793_, 8, v___x_1755_);
lean_ctor_set(v___x_1793_, 9, v___x_1771_);
lean_ctor_set(v___x_1793_, 10, v___x_1784_);
lean_ctor_set(v___x_1793_, 11, v___x_1789_);
lean_ctor_set(v___x_1793_, 12, v___x_1787_);
lean_ctor_set(v___x_1793_, 13, v___x_1790_);
lean_ctor_set(v___x_1793_, 14, v___x_1773_);
lean_ctor_set(v___x_1793_, 15, v___x_1791_);
lean_ctor_set(v___x_1793_, 16, v___x_1769_);
lean_ctor_set(v___x_1793_, 17, v___x_1788_);
lean_ctor_set(v___x_1793_, 18, v___x_1792_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 1, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 2, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 3, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 4, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 5, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 6, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 7, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 8, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 9, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 10, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 11, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 12, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 13, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 14, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 15, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 16, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 17, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 18, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 19, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 20, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 21, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 22, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 23, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 24, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 25, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 26, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 27, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 28, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 29, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 30, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 31, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 32, v___x_1770_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 33, v___x_1752_);
lean_ctor_set_uint8(v___x_1793_, sizeof(void*)*19 + 34, v___x_1752_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_1793_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___f_1798_; 
lean_inc(v___y_1782_);
v___x_1796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1796_, 0, v___y_1782_);
v___x_1797_ = lean_box(v___x_1770_);
v___f_1798_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___boxed), 21, 11);
lean_closure_set(v___f_1798_, 0, v___x_1796_);
lean_closure_set(v___f_1798_, 1, v___y_1780_);
lean_closure_set(v___f_1798_, 2, v___y_1782_);
lean_closure_set(v___f_1798_, 3, v___x_1797_);
lean_closure_set(v___f_1798_, 4, v___x_1742_);
lean_closure_set(v___f_1798_, 5, v___x_1743_);
lean_closure_set(v___f_1798_, 6, v___x_1744_);
lean_closure_set(v___f_1798_, 7, v___x_1750_);
lean_closure_set(v___f_1798_, 8, v_tk_1756_);
lean_closure_set(v___f_1798_, 9, v_typesStx_1758_);
lean_closure_set(v___f_1798_, 10, v___x_1755_);
return l_Lean_Meta_Grind_GrindM_run___redArg(v___f_1798_, v___y_1794_, v___x_1792_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
}
else
{
uint8_t v_tag_1801_; 
lean_dec(v___y_1782_);
lean_dec(v___y_1780_);
lean_dec(v_typesStx_1758_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
v_tag_1801_ = 1;
struct lean_results_1 _res = {v___y_1794_, v_tag_1801_};
return _res;
}
}
else
{
uint8_t v_tag_1802_; 
lean_dec(v___y_1780_);
lean_dec(v_typesStx_1758_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v___y_1782_, v_tag_1802_};
return _res;
}
}
else
{
uint8_t v_tag_1803_; 
lean_dec(v_typesStx_1758_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v___y_1780_, v_tag_1803_};
return _res;
}
}
else
{
uint8_t v_tag_1804_; 
lean_dec(v___y_1776_);
lean_dec(v_typesStx_1758_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
v_tag_1804_ = 1;
struct lean_results_1 _res = {v___y_1778_, v_tag_1804_};
return _res;
}
}
else
{
uint8_t v_tag_1805_; 
lean_dec(v_typesStx_1758_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v___y_1776_, v_tag_1805_};
return _res;
}
}
else
{
lean_dec(v_typesStx_1758_);
lean_dec(v_tk_1756_);
lean_dec(v___x_1750_);
struct lean_results_1 _res = {v___y_1767_, v___y_1768_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___boxed(lean_object* v_x_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_){
_start:
{
lean_object* v_res_1829_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic(v_x_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_, v_a_1827_);
v_res_1829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1829_, 0, _res.v0);
}
lean_dec(v_a_1827_);
lean_dec_ref(v_a_1826_);
lean_dec(v_a_1825_);
lean_dec_ref(v_a_1824_);
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
return v_res_1829_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1(){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1838_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1839_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___closed__1));
v___x_1840_ = ((lean_object*)(l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___closed__1));
v___x_1841_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1838_, v___x_1839_, v___x_1840_, v___x_1841_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___boxed(lean_object* v_a_1844_){
_start:
{
lean_object* v_res_1845_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1();
v_res_1845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1845_, 0, _res.v0);
}
return v_res_1845_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_1852_, lean_object* v_x_1853_){
_start:
{
if (lean_obj_tag(v_x_1853_) == 1)
{
lean_object* v_pre_1854_; 
v_pre_1854_ = lean_ctor_get(v_x_1853_, 0);
switch(lean_obj_tag(v_pre_1854_))
{
case 1:
{
lean_object* v_pre_1855_; 
v_pre_1855_ = lean_ctor_get(v_pre_1854_, 0);
switch(lean_obj_tag(v_pre_1855_))
{
case 0:
{
lean_object* v_str_1856_; lean_object* v_str_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
v_str_1856_ = lean_ctor_get(v_x_1853_, 1);
v_str_1857_ = lean_ctor_get(v_pre_1854_, 1);
v___x_1858_ = ((lean_object*)(l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___closed__0));
v___x_1859_ = lean_string_dec_eq(v_str_1857_, v___x_1858_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1));
v___x_1861_ = lean_string_dec_eq(v_str_1857_, v___x_1860_);
if (v___x_1861_ == 0)
{
return v___x_1861_;
}
else
{
lean_object* v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_1863_ = lean_string_dec_eq(v_str_1856_, v___x_1862_);
if (v___x_1863_ == 0)
{
return v___x_1863_;
}
else
{
return v_suppressElabErrors_1852_;
}
}
}
else
{
lean_object* v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_1865_ = lean_string_dec_eq(v_str_1856_, v___x_1864_);
if (v___x_1865_ == 0)
{
return v___x_1865_;
}
else
{
return v_suppressElabErrors_1852_;
}
}
}
case 1:
{
lean_object* v_pre_1866_; 
v_pre_1866_ = lean_ctor_get(v_pre_1855_, 0);
if (lean_obj_tag(v_pre_1866_) == 0)
{
lean_object* v_str_1867_; lean_object* v_str_1868_; lean_object* v_str_1869_; lean_object* v___x_1870_; uint8_t v___x_1871_; 
v_str_1867_ = lean_ctor_get(v_x_1853_, 1);
v_str_1868_ = lean_ctor_get(v_pre_1854_, 1);
v_str_1869_ = lean_ctor_get(v_pre_1855_, 1);
v___x_1870_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_1871_ = lean_string_dec_eq(v_str_1869_, v___x_1870_);
if (v___x_1871_ == 0)
{
return v___x_1871_;
}
else
{
lean_object* v___x_1872_; uint8_t v___x_1873_; 
v___x_1872_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_1873_ = lean_string_dec_eq(v_str_1868_, v___x_1872_);
if (v___x_1873_ == 0)
{
return v___x_1873_;
}
else
{
lean_object* v___x_1874_; uint8_t v___x_1875_; 
v___x_1874_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_1875_ = lean_string_dec_eq(v_str_1867_, v___x_1874_);
if (v___x_1875_ == 0)
{
return v___x_1875_;
}
else
{
return v_suppressElabErrors_1852_;
}
}
}
}
else
{
uint8_t v___x_1876_; 
v___x_1876_ = 0;
return v___x_1876_;
}
}
default: 
{
uint8_t v___x_1877_; 
v___x_1877_ = 0;
return v___x_1877_;
}
}
}
case 0:
{
lean_object* v_str_1878_; lean_object* v___x_1879_; uint8_t v___x_1880_; 
v_str_1878_ = lean_ctor_get(v_x_1853_, 1);
v___x_1879_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_1880_ = lean_string_dec_eq(v_str_1878_, v___x_1879_);
if (v___x_1880_ == 0)
{
return v___x_1880_;
}
else
{
return v_suppressElabErrors_1852_;
}
}
default: 
{
uint8_t v___x_1881_; 
v___x_1881_ = 0;
return v___x_1881_;
}
}
}
else
{
uint8_t v___x_1882_; 
v___x_1882_ = 0;
return v___x_1882_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_1883_, lean_object* v_x_1884_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1885_; uint8_t v_res_1886_; lean_object* v_r_1887_; 
v_suppressElabErrors_boxed_1885_ = lean_unbox(v_suppressElabErrors_1883_);
v_res_1886_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_1885_, v_x_1884_);
lean_dec(v_x_1884_);
v_r_1887_ = lean_box(v_res_1886_);
return v_r_1887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1(lean_object* v_ref_1888_, lean_object* v_msgData_1889_, uint8_t v_severity_1890_, uint8_t v_isSilent_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_){
_start:
{
lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; uint8_t v___y_1903_; uint8_t v___y_1904_; lean_object* v_toCold_1905_; lean_object* v___y_1906_; lean_object* v___y_1935_; lean_object* v___y_1936_; lean_object* v___y_1937_; lean_object* v___y_1938_; uint8_t v___y_1939_; uint8_t v___y_1940_; uint8_t v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1956_; lean_object* v___y_1957_; uint8_t v___y_1958_; lean_object* v___y_1959_; uint8_t v___y_1960_; uint8_t v___y_1961_; lean_object* v___y_1962_; uint8_t v___y_1966_; uint8_t v___y_1967_; uint8_t v___x_1977_; uint8_t v___y_1979_; uint8_t v___x_1985_; 
v___x_1977_ = 2;
v___x_1985_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1890_, v___x_1977_);
if (v___x_1985_ == 0)
{
v___y_1979_ = v___x_1985_;
goto v___jp_1978_;
}
else
{
uint8_t v___x_1986_; 
lean_inc_ref(v_msgData_1889_);
v___x_1986_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1889_);
if (v___x_1986_ == 0)
{
v___y_1979_ = v___x_1986_;
goto v___jp_1978_;
}
else
{
lean_object* v___x_1987_; uint8_t v_tag_1988_; 
lean_dec_ref(v_msgData_1889_);
v___x_1987_ = lean_box(0);
v_tag_1988_ = 0;
struct lean_results_1 _res = {v___x_1987_, v_tag_1988_};
return _res;
}
}
v___jp_1897_:
{
lean_object* v_currNamespace_1907_; lean_object* v_openDecls_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v_env_1913_; lean_object* v_nextMacroScope_1914_; lean_object* v_ngen_1915_; lean_object* v_auxDeclNGen_1916_; lean_object* v_traceState_1917_; lean_object* v_cache_1918_; lean_object* v_recordedDeps_1919_; lean_object* v_messages_1920_; lean_object* v_infoState_1921_; lean_object* v_snapshotTasks_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1933_; 
v_currNamespace_1907_ = lean_ctor_get(v_toCold_1905_, 4);
v_openDecls_1908_ = lean_ctor_get(v_toCold_1905_, 5);
lean_inc(v_openDecls_1908_);
lean_inc(v_currNamespace_1907_);
v___x_1909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1909_, 0, v_currNamespace_1907_);
lean_ctor_set(v___x_1909_, 1, v_openDecls_1908_);
v___x_1910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1909_);
lean_ctor_set(v___x_1910_, 1, v___y_1898_);
lean_inc_ref(v___y_1900_);
lean_inc_ref(v___y_1902_);
v___x_1911_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1911_, 0, v___y_1902_);
lean_ctor_set(v___x_1911_, 1, v___y_1899_);
lean_ctor_set(v___x_1911_, 2, v___y_1901_);
lean_ctor_set(v___x_1911_, 3, v___y_1900_);
lean_ctor_set(v___x_1911_, 4, v___x_1910_);
lean_ctor_set_uint8(v___x_1911_, sizeof(void*)*5, v___y_1904_);
lean_ctor_set_uint8(v___x_1911_, sizeof(void*)*5 + 1, v___y_1903_);
lean_ctor_set_uint8(v___x_1911_, sizeof(void*)*5 + 2, v_isSilent_1891_);
v___x_1912_ = lean_st_ref_take(v___y_1906_);
v_env_1913_ = lean_ctor_get(v___x_1912_, 0);
v_nextMacroScope_1914_ = lean_ctor_get(v___x_1912_, 1);
v_ngen_1915_ = lean_ctor_get(v___x_1912_, 2);
v_auxDeclNGen_1916_ = lean_ctor_get(v___x_1912_, 3);
v_traceState_1917_ = lean_ctor_get(v___x_1912_, 4);
v_cache_1918_ = lean_ctor_get(v___x_1912_, 5);
v_recordedDeps_1919_ = lean_ctor_get(v___x_1912_, 6);
v_messages_1920_ = lean_ctor_get(v___x_1912_, 7);
v_infoState_1921_ = lean_ctor_get(v___x_1912_, 8);
v_snapshotTasks_1922_ = lean_ctor_get(v___x_1912_, 9);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1912_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1924_ = v___x_1912_;
v_isShared_1925_ = v_isSharedCheck_1933_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_snapshotTasks_1922_);
lean_inc(v_infoState_1921_);
lean_inc(v_messages_1920_);
lean_inc(v_recordedDeps_1919_);
lean_inc(v_cache_1918_);
lean_inc(v_traceState_1917_);
lean_inc(v_auxDeclNGen_1916_);
lean_inc(v_ngen_1915_);
lean_inc(v_nextMacroScope_1914_);
lean_inc(v_env_1913_);
lean_dec(v___x_1912_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1933_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1929_; 
v___x_1926_ = lean_box(0);
v___x_1927_ = l_Lean_MessageLog_add(v___x_1911_, v_messages_1920_);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 7, v___x_1927_);
v___x_1929_ = v___x_1924_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_env_1913_);
lean_ctor_set(v_reuseFailAlloc_1932_, 1, v_nextMacroScope_1914_);
lean_ctor_set(v_reuseFailAlloc_1932_, 2, v_ngen_1915_);
lean_ctor_set(v_reuseFailAlloc_1932_, 3, v_auxDeclNGen_1916_);
lean_ctor_set(v_reuseFailAlloc_1932_, 4, v_traceState_1917_);
lean_ctor_set(v_reuseFailAlloc_1932_, 5, v_cache_1918_);
lean_ctor_set(v_reuseFailAlloc_1932_, 6, v_recordedDeps_1919_);
lean_ctor_set(v_reuseFailAlloc_1932_, 7, v___x_1927_);
lean_ctor_set(v_reuseFailAlloc_1932_, 8, v_infoState_1921_);
lean_ctor_set(v_reuseFailAlloc_1932_, 9, v_snapshotTasks_1922_);
v___x_1929_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_object* v___x_1930_; uint8_t v_tag_1931_; 
v___x_1930_ = lean_st_ref_put(v___y_1906_, v___x_1929_);
v_tag_1931_ = 0;
struct lean_results_1 _res = {v___x_1926_, v_tag_1931_};
return _res;
}
}
}
v___jp_1934_:
{
lean_object* v_fileName_1943_; lean_object* v_fileMap_1944_; lean_object* v___x_1945_; lean_object* v___y_1946_; uint8_t v___y_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v_fileName_1943_ = lean_ctor_get(v___y_1937_, 0);
v_fileMap_1944_ = lean_ctor_get(v___y_1937_, 1);
v___x_1945_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1889_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__0(v___x_1945_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_);
v___y_1946_ = _res.v0;
v___y_1947_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1944_, 2);
v___x_1948_ = l_Lean_FileMap_toPosition(v_fileMap_1944_, v___y_1938_);
lean_dec(v___y_1938_);
v___x_1949_ = l_Lean_FileMap_toPosition(v_fileMap_1944_, v___y_1942_);
lean_dec(v___y_1942_);
v___x_1950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1949_);
v___x_1951_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__5));
if (v___y_1941_ == 0)
{
lean_dec_ref(v___y_1936_);
v___y_1898_ = v___y_1946_;
v___y_1899_ = v___x_1948_;
v___y_1900_ = v___x_1951_;
v___y_1901_ = v___x_1950_;
v___y_1902_ = v_fileName_1943_;
v___y_1903_ = v___y_1940_;
v___y_1904_ = v___y_1939_;
v_toCold_1905_ = v___y_1935_;
v___y_1906_ = v___y_1895_;
goto v___jp_1897_;
}
else
{
uint8_t v___x_1952_; 
lean_inc(v___y_1946_);
v___x_1952_ = l_Lean_MessageData_hasTag(v___y_1936_, v___y_1946_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; uint8_t v_tag_1954_; 
lean_dec_ref_known(v___x_1950_, 1);
lean_dec_ref(v___x_1948_);
lean_dec(v___y_1946_);
v___x_1953_ = lean_box(0);
v_tag_1954_ = 0;
struct lean_results_1 _res = {v___x_1953_, v_tag_1954_};
return _res;
}
else
{
v___y_1898_ = v___y_1946_;
v___y_1899_ = v___x_1948_;
v___y_1900_ = v___x_1951_;
v___y_1901_ = v___x_1950_;
v___y_1902_ = v_fileName_1943_;
v___y_1903_ = v___y_1940_;
v___y_1904_ = v___y_1939_;
v_toCold_1905_ = v___y_1935_;
v___y_1906_ = v___y_1895_;
goto v___jp_1897_;
}
}
}
v___jp_1955_:
{
lean_object* v___x_1963_; 
v___x_1963_ = l_Lean_Syntax_getTailPos_x3f(v___y_1959_, v___y_1961_);
lean_dec(v___y_1959_);
if (!lean_is_scalar(v___x_1963_))
{
lean_object* v_val_1964_; 
v_val_1964_ = lean_ctor_get(v___x_1963_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v___x_1963_, 1);
v___y_1935_ = v___y_1956_;
v___y_1936_ = v___y_1957_;
v___y_1937_ = v___y_1956_;
v___y_1938_ = v___y_1962_;
v___y_1939_ = v___y_1961_;
v___y_1940_ = v___y_1960_;
v___y_1941_ = v___y_1958_;
v___y_1942_ = v_val_1964_;
goto v___jp_1934_;
}
else
{
lean_inc(v___y_1962_);
v___y_1935_ = v___y_1956_;
v___y_1936_ = v___y_1957_;
v___y_1937_ = v___y_1956_;
v___y_1938_ = v___y_1962_;
v___y_1939_ = v___y_1961_;
v___y_1940_ = v___y_1960_;
v___y_1941_ = v___y_1958_;
v___y_1942_ = v___y_1962_;
goto v___jp_1934_;
}
}
v___jp_1965_:
{
lean_object* v_toCold_1968_; lean_object* v_ref_1969_; uint8_t v_suppressElabErrors_1970_; lean_object* v___x_1971_; lean_object* v___f_1972_; lean_object* v_ref_1973_; lean_object* v___x_1974_; 
v_toCold_1968_ = lean_ctor_get(v___y_1894_, 0);
v_ref_1969_ = lean_ctor_get(v___y_1894_, 2);
v_suppressElabErrors_1970_ = lean_ctor_get_uint8(v___y_1894_, sizeof(void*)*3 + 2);
v___x_1971_ = lean_box(v_suppressElabErrors_1970_);
v___f_1972_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1972_, 0, v___x_1971_);
v_ref_1973_ = l_Lean_replaceRef(v_ref_1888_, v_ref_1969_);
v___x_1974_ = l_Lean_Syntax_getPos_x3f(v_ref_1973_, v___y_1966_);
if (!lean_is_scalar(v___x_1974_))
{
lean_object* v_val_1976_; 
v_val_1976_ = lean_ctor_get(v___x_1974_, 0);
lean_inc(v_val_1976_);
lean_dec_ref_known(v___x_1974_, 1);
v___y_1956_ = v_toCold_1968_;
v___y_1957_ = v___f_1972_;
v___y_1958_ = v_suppressElabErrors_1970_;
v___y_1959_ = v_ref_1973_;
v___y_1960_ = v___y_1967_;
v___y_1961_ = v___y_1966_;
v___y_1962_ = v_val_1976_;
goto v___jp_1955_;
}
else
{
lean_object* v___x_1975_; 
v___x_1975_ = lean_unsigned_to_nat(0u);
v___y_1956_ = v_toCold_1968_;
v___y_1957_ = v___f_1972_;
v___y_1958_ = v_suppressElabErrors_1970_;
v___y_1959_ = v_ref_1973_;
v___y_1960_ = v___y_1967_;
v___y_1961_ = v___y_1966_;
v___y_1962_ = v___x_1975_;
goto v___jp_1955_;
}
}
v___jp_1978_:
{
uint8_t v___x_1980_; uint8_t v___x_1981_; 
v___x_1980_ = 1;
v___x_1981_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1890_, v___x_1980_);
if (v___x_1981_ == 0)
{
v___y_1966_ = v___y_1979_;
v___y_1967_ = v_severity_1890_;
goto v___jp_1965_;
}
else
{
lean_object* v___x_1982_; lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1982_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1894_);
v___x_1983_ = l_Lean_warningAsError;
v___x_1984_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Tactic_BVDecide_BVCheck_getSrcDir_spec__0_spec__1_spec__2(v___x_1982_, v___x_1983_);
lean_dec_ref(v___x_1982_);
if (v___x_1984_ == 0)
{
v___y_1966_ = v___y_1979_;
v___y_1967_ = v_severity_1890_;
goto v___jp_1965_;
}
else
{
v___y_1966_ = v___y_1979_;
v___y_1967_ = v___x_1977_;
goto v___jp_1965_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_1989_, lean_object* v_msgData_1990_, lean_object* v_severity_1991_, lean_object* v_isSilent_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
uint8_t v_severity_boxed_1998_; uint8_t v_isSilent_boxed_1999_; lean_object* v_res_2000_; 
v_severity_boxed_1998_ = lean_unbox(v_severity_1991_);
v_isSilent_boxed_1999_ = lean_unbox(v_isSilent_1992_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1(v_ref_1989_, v_msgData_1990_, v_severity_boxed_1998_, v_isSilent_boxed_1999_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v_res_2000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2000_, 0, _res.v0);
}
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
lean_dec(v_ref_1989_);
return v_res_2000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0(lean_object* v_msgData_2001_, uint8_t v_severity_2002_, uint8_t v_isSilent_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_){
_start:
{
lean_object* v_ref_2009_; 
v_ref_2009_ = lean_ctor_get(v___y_2006_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0_spec__1(v_ref_2009_, v_msgData_2001_, v_severity_2002_, v_isSilent_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0___boxed(lean_object* v_msgData_2012_, lean_object* v_severity_2013_, lean_object* v_isSilent_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
uint8_t v_severity_boxed_2020_; uint8_t v_isSilent_boxed_2021_; lean_object* v_res_2022_; 
v_severity_boxed_2020_ = lean_unbox(v_severity_2013_);
v_isSilent_boxed_2021_ = lean_unbox(v_isSilent_2014_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0(v_msgData_2012_, v_severity_boxed_2020_, v_isSilent_boxed_2021_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v_res_2022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2022_, 0, _res.v0);
}
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
return v_res_2022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0(lean_object* v_msgData_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_){
_start:
{
uint8_t v___x_2029_; uint8_t v___x_2030_; 
v___x_2029_ = 1;
v___x_2030_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0_spec__0(v_msgData_2023_, v___x_2029_, v___x_2030_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0___boxed(lean_object* v_msgData_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
lean_object* v_res_2039_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0(v_msgData_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
v_res_2039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2039_, 0, _res.v0);
}
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
return v_res_2039_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__2));
v___x_2045_ = l_Lean_stringToMessageData(v___x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0(lean_object* v___x_2046_, lean_object* v___x_2047_, lean_object* v___x_2048_, lean_object* v___x_2049_, lean_object* v_tk_2050_, lean_object* v_typesStx_2051_, lean_object* v___x_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
lean_object* v_ref_2058_; uint8_t v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___y_2069_; 
v_ref_2058_ = lean_ctor_get(v___y_2055_, 2);
v___x_2059_ = 0;
v___x_2060_ = l_Lean_SourceInfo_fromRef(v_ref_2058_, v___x_2059_);
v___x_2061_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__1));
v___x_2062_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__0));
v___x_2063_ = l_Lean_Name_mkStr4(v___x_2046_, v___x_2047_, v___x_2048_, v___x_2062_);
v___x_2064_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__1));
lean_inc(v___x_2060_);
v___x_2065_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2060_);
lean_ctor_set(v___x_2065_, 1, v___x_2064_);
v___x_2066_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__3));
v___x_2067_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4, &l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__0___closed__4);
if (lean_obj_tag(v_typesStx_2051_) == 1)
{
lean_object* v_val_2085_; lean_object* v___x_2086_; 
v_val_2085_ = lean_ctor_get(v_typesStx_2051_, 0);
lean_inc(v_val_2085_);
lean_dec_ref_known(v_typesStx_2051_, 1);
v___x_2086_ = l_Array_mkArray1___redArg(v_val_2085_);
v___y_2069_ = v___x_2086_;
goto v___jp_2068_;
}
else
{
lean_object* v___x_2087_; 
lean_dec(v_typesStx_2051_);
v___x_2087_ = lean_mk_empty_array_with_capacity(v___x_2052_);
v___y_2069_ = v___x_2087_;
goto v___jp_2068_;
}
v___jp_2068_:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___y_2074_; uint8_t v___y_2075_; 
v___x_2070_ = l_Array_append___redArg(v___x_2067_, v___y_2069_);
lean_dec_ref(v___y_2069_);
lean_inc(v___x_2060_);
v___x_2071_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2060_);
lean_ctor_set(v___x_2071_, 1, v___x_2066_);
lean_ctor_set(v___x_2071_, 2, v___x_2070_);
v___x_2072_ = l_Lean_Syntax_node3(v___x_2060_, v___x_2063_, v___x_2065_, v___x_2049_, v___x_2071_);
v___x_2073_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__3, &l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___closed__3);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Elab_Tactic_BVDecide_evalBvCheckTactic_spec__0(v___x_2073_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
if (v___y_2075_ == 0)
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; uint8_t v___x_2081_; lean_object* v___x_2082_; 
lean_dec(v___y_2074_);
v___x_2076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2061_);
lean_ctor_set(v___x_2076_, 1, v___x_2072_);
v___x_2077_ = lean_box(0);
v___x_2078_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2076_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
lean_ctor_set(v___x_2078_, 2, v___x_2077_);
lean_ctor_set(v___x_2078_, 3, v___x_2077_);
lean_ctor_set(v___x_2078_, 4, v___x_2077_);
lean_ctor_set(v___x_2078_, 5, v___x_2077_);
lean_inc(v_ref_2058_);
v___x_2079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2079_, 0, v_ref_2058_);
v___x_2080_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___lam__1___closed__2));
v___x_2081_ = 4;
v___x_2082_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_2050_, v___x_2078_, v___x_2079_, v___x_2080_, v___x_2077_, v___x_2081_, v___x_2082_, v___y_2055_, v___y_2056_);
}
else
{
lean_dec(v___x_2072_);
lean_dec(v_tk_2050_);
struct lean_results_1 _res = {v___y_2074_, v___y_2075_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___boxed(lean_object* v___x_2088_, lean_object* v___x_2089_, lean_object* v___x_2090_, lean_object* v___x_2091_, lean_object* v_tk_2092_, lean_object* v_typesStx_2093_, lean_object* v___x_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v_res_2100_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0(v___x_2088_, v___x_2089_, v___x_2090_, v___x_2091_, v_tk_2092_, v_typesStx_2093_, v___x_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_);
v_res_2100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2100_, 0, _res.v0);
}
lean_dec(v___y_2098_);
lean_dec_ref(v___y_2097_);
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___x_2094_);
return v_res_2100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic(lean_object* v_x_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_){
_start:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; 
v___x_2119_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__0));
v___x_2120_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__1));
v___x_2121_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_ensureBvDecide___closed__1));
v___x_2122_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0));
lean_inc(v_x_2109_);
v___x_2123_ = l_Lean_Syntax_isOfKind(v_x_2109_, v___x_2122_);
if (v___x_2123_ == 0)
{
lean_dec(v_x_2109_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; uint8_t v___x_2129_; 
v___x_2126_ = lean_unsigned_to_nat(1u);
v___x_2127_ = l_Lean_Syntax_getArg(v_x_2109_, v___x_2126_);
v___x_2128_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5));
lean_inc(v___x_2127_);
v___x_2129_ = l_Lean_Syntax_isOfKind(v___x_2127_, v___x_2128_);
if (v___x_2129_ == 0)
{
lean_dec(v___x_2127_);
lean_dec(v_x_2109_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_2132_; lean_object* v_tk_2133_; lean_object* v_typesStx_2135_; lean_object* v___y_2136_; lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2139_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___x_2190_; lean_object* v___x_2191_; uint8_t v___x_2192_; 
v___x_2132_ = lean_unsigned_to_nat(0u);
v_tk_2133_ = l_Lean_Syntax_getArg(v_x_2109_, v___x_2132_);
v___x_2190_ = lean_unsigned_to_nat(2u);
v___x_2191_ = l_Lean_Syntax_getArg(v_x_2109_, v___x_2190_);
v___x_2192_ = l_Lean_Syntax_isNone(v___x_2191_);
if (v___x_2192_ == 0)
{
uint8_t v___x_2193_; 
lean_inc(v___x_2191_);
v___x_2193_ = l_Lean_Syntax_matchesNull(v___x_2191_, v___x_2126_);
if (v___x_2193_ == 0)
{
lean_dec(v___x_2191_);
lean_dec(v_tk_2133_);
lean_dec(v___x_2127_);
lean_dec(v_x_2109_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v_typesStx_2196_; lean_object* v___x_2197_; uint8_t v___x_2198_; 
v_typesStx_2196_ = l_Lean_Syntax_getArg(v___x_2191_, v___x_2132_);
lean_dec(v___x_2191_);
v___x_2197_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7));
lean_inc(v_typesStx_2196_);
v___x_2198_ = l_Lean_Syntax_isOfKind(v_typesStx_2196_, v___x_2197_);
if (v___x_2198_ == 0)
{
lean_dec(v_typesStx_2196_);
lean_dec(v_tk_2133_);
lean_dec(v___x_2127_);
lean_dec(v_x_2109_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_2201_; 
v___x_2201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2201_, 0, v_typesStx_2196_);
v_typesStx_2135_ = v___x_2201_;
v___y_2136_ = v_a_2110_;
v___y_2137_ = v_a_2111_;
v___y_2138_ = v_a_2112_;
v___y_2139_ = v_a_2113_;
v___y_2140_ = v_a_2114_;
v___y_2141_ = v_a_2115_;
v___y_2142_ = v_a_2116_;
v___y_2143_ = v_a_2117_;
goto v___jp_2134_;
}
}
}
else
{
lean_object* v___x_2202_; 
lean_dec(v___x_2191_);
v___x_2202_ = lean_box(0);
v_typesStx_2135_ = v___x_2202_;
v___y_2136_ = v_a_2110_;
v___y_2137_ = v_a_2111_;
v___y_2138_ = v_a_2112_;
v___y_2139_ = v_a_2113_;
v___y_2140_ = v_a_2114_;
v___y_2141_ = v_a_2115_;
v___y_2142_ = v_a_2116_;
v___y_2143_ = v_a_2117_;
goto v___jp_2134_;
}
v___jp_2134_:
{
lean_object* v___x_2144_; lean_object* v_path_2145_; lean_object* v___x_2146_; uint8_t v___x_2147_; 
v___x_2144_ = lean_unsigned_to_nat(3u);
v_path_2145_ = l_Lean_Syntax_getArg(v_x_2109_, v___x_2144_);
lean_dec(v_x_2109_);
v___x_2146_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__2));
lean_inc(v_path_2145_);
v___x_2147_ = l_Lean_Syntax_isOfKind(v_path_2145_, v___x_2146_);
if (v___x_2147_ == 0)
{
lean_dec(v_path_2145_);
lean_dec(v_typesStx_2135_);
lean_dec(v_tk_2133_);
lean_dec(v___x_2127_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___f_2150_; lean_object* v___y_2151_; uint8_t v___y_2152_; 
lean_inc(v_typesStx_2135_);
lean_inc(v___x_2127_);
v___f_2150_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___lam__0___boxed), 12, 7);
lean_closure_set(v___f_2150_, 0, v___x_2119_);
lean_closure_set(v___f_2150_, 1, v___x_2120_);
lean_closure_set(v___f_2150_, 2, v___x_2121_);
lean_closure_set(v___f_2150_, 3, v___x_2127_);
lean_closure_set(v___f_2150_, 4, v_tk_2133_);
lean_closure_set(v___f_2150_, 5, v_typesStx_2135_);
lean_closure_set(v___f_2150_, 6, v___x_2132_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(v___y_2142_, v___y_2143_);
v___y_2151_ = _res.v0;
v___y_2152_ = _res.v1;
}
if (v___y_2152_ == 0)
{
lean_object* v___x_2153_; uint8_t v___x_2154_; lean_object* v___x_2155_; uint8_t v___x_2156_; lean_object* v___x_2157_; uint8_t v___x_2158_; lean_object* v___x_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; 
lean_dec(v___y_2151_);
v___x_2153_ = lean_unsigned_to_nat(10u);
v___x_2154_ = 0;
v___x_2155_ = lean_unsigned_to_nat(100000u);
v___x_2156_ = 0;
v___x_2157_ = lean_unsigned_to_nat(1000u);
v___x_2158_ = 1;
v___x_2159_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v___x_2159_, 0, v___x_2153_);
lean_ctor_set(v___x_2159_, 1, v___x_2155_);
lean_ctor_set(v___x_2159_, 2, v___x_2157_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 1, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 2, v___x_2154_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 3, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 4, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 5, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 6, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 7, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 8, v___x_2154_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 9, v___x_2154_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 10, v___x_2156_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 11, v___x_2154_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 12, v___x_2154_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 13, v___x_2158_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 14, v___x_2129_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 15, v___x_2129_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(v___x_2127_, v___x_2159_, v___x_2129_, v___y_2136_, v___y_2142_, v___y_2143_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
if (v___y_2161_ == 0)
{
lean_object* v___y_2162_; uint8_t v___y_2163_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(v_typesStx_2135_, v___y_2160_, v___y_2142_, v___y_2143_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
if (v___y_2163_ == 0)
{
lean_object* v___x_2164_; lean_object* v___y_2165_; uint8_t v___y_2166_; 
v___x_2164_ = l_Lean_TSyntax_getString(v_path_2145_);
lean_dec(v_path_2145_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_BVCheck_mkContext(v___x_2164_, v___y_2160_, v___y_2162_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
v___y_2165_ = _res.v0;
v___y_2166_ = _res.v1;
}
if (v___y_2166_ == 0)
{
lean_object* v___y_2167_; uint8_t v___y_2168_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2137_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
v___y_2167_ = _res.v0;
v___y_2168_ = _res.v1;
}
if (v___y_2168_ == 0)
{
lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___y_2179_; uint8_t v___y_2180_; 
v___x_2169_ = lean_unsigned_to_nat(1024u);
v___x_2170_ = lean_unsigned_to_nat(9u);
v___x_2171_ = lean_unsigned_to_nat(5u);
v___x_2172_ = lean_unsigned_to_nat(8u);
v___x_2173_ = lean_unsigned_to_nat(50u);
v___x_2174_ = lean_unsigned_to_nat(10000u);
v___x_2175_ = lean_unsigned_to_nat(16u);
v___x_2176_ = lean_unsigned_to_nat(1048576u);
v___x_2177_ = lean_box(0);
v___x_2178_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_2178_, 0, v___x_2169_);
lean_ctor_set(v___x_2178_, 1, v___x_2170_);
lean_ctor_set(v___x_2178_, 2, v___x_2171_);
lean_ctor_set(v___x_2178_, 3, v___x_2172_);
lean_ctor_set(v___x_2178_, 4, v___x_2172_);
lean_ctor_set(v___x_2178_, 5, v___x_2157_);
lean_ctor_set(v___x_2178_, 6, v___x_2157_);
lean_ctor_set(v___x_2178_, 7, v___x_2173_);
lean_ctor_set(v___x_2178_, 8, v___x_2132_);
lean_ctor_set(v___x_2178_, 9, v___x_2155_);
lean_ctor_set(v___x_2178_, 10, v___x_2169_);
lean_ctor_set(v___x_2178_, 11, v___x_2174_);
lean_ctor_set(v___x_2178_, 12, v___x_2172_);
lean_ctor_set(v___x_2178_, 13, v___x_2175_);
lean_ctor_set(v___x_2178_, 14, v___x_2157_);
lean_ctor_set(v___x_2178_, 15, v___x_2176_);
lean_ctor_set(v___x_2178_, 16, v___x_2153_);
lean_ctor_set(v___x_2178_, 17, v___x_2173_);
lean_ctor_set(v___x_2178_, 18, v___x_2177_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 1, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 2, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 3, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 4, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 5, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 6, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 7, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 8, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 9, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 10, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 11, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 12, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 13, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 14, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 15, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 16, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 17, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 18, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 19, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 20, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 21, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 22, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 23, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 24, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 25, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 26, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 27, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 28, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 29, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 30, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 31, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 32, v___x_2154_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 33, v___x_2129_);
lean_ctor_set_uint8(v___x_2178_, sizeof(void*)*19 + 34, v___x_2129_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_2178_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
v___y_2179_ = _res.v0;
v___y_2180_ = _res.v1;
}
if (v___y_2180_ == 0)
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2181_, 0, v___y_2167_);
v___x_2182_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___boxed), 13, 3);
lean_closure_set(v___x_2182_, 0, v___x_2181_);
lean_closure_set(v___x_2182_, 1, v___y_2165_);
lean_closure_set(v___x_2182_, 2, v___f_2150_);
return l_Lean_Meta_Grind_GrindM_run___redArg(v___x_2182_, v___y_2179_, v___x_2177_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
}
else
{
uint8_t v_tag_2185_; 
lean_dec(v___y_2167_);
lean_dec(v___y_2165_);
lean_dec_ref(v___f_2150_);
v_tag_2185_ = 1;
struct lean_results_1 _res = {v___y_2179_, v_tag_2185_};
return _res;
}
}
else
{
uint8_t v_tag_2186_; 
lean_dec(v___y_2165_);
lean_dec_ref(v___f_2150_);
v_tag_2186_ = 1;
struct lean_results_1 _res = {v___y_2167_, v_tag_2186_};
return _res;
}
}
else
{
uint8_t v_tag_2187_; 
lean_dec_ref(v___f_2150_);
v_tag_2187_ = 1;
struct lean_results_1 _res = {v___y_2165_, v_tag_2187_};
return _res;
}
}
else
{
uint8_t v_tag_2188_; 
lean_dec(v___y_2160_);
lean_dec_ref(v___f_2150_);
lean_dec(v_path_2145_);
v_tag_2188_ = 1;
struct lean_results_1 _res = {v___y_2162_, v_tag_2188_};
return _res;
}
}
else
{
uint8_t v_tag_2189_; 
lean_dec_ref(v___f_2150_);
lean_dec(v_path_2145_);
lean_dec(v_typesStx_2135_);
v_tag_2189_ = 1;
struct lean_results_1 _res = {v___y_2160_, v_tag_2189_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2150_);
lean_dec(v_path_2145_);
lean_dec(v_typesStx_2135_);
lean_dec(v___x_2127_);
struct lean_results_1 _res = {v___y_2151_, v___y_2152_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___boxed(lean_object* v_x_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_){
_start:
{
lean_object* v_res_2213_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic(v_x_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_);
v_res_2213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2213_, 0, _res.v0);
}
lean_dec(v_a_2211_);
lean_dec_ref(v_a_2210_);
lean_dec(v_a_2209_);
lean_dec_ref(v_a_2208_);
lean_dec(v_a_2207_);
lean_dec_ref(v_a_2206_);
lean_dec(v_a_2205_);
lean_dec_ref(v_a_2204_);
return v_res_2213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1(){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2222_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2223_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___closed__0));
v___x_2224_ = ((lean_object*)(l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___closed__1));
v___x_2225_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2222_, v___x_2223_, v___x_2224_, v___x_2225_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___boxed(lean_object* v_a_2228_){
_start:
{
lean_object* v_res_2229_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1();
v_res_2229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2229_, 0, _res.v0);
}
return v_res_2229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___lam__0(lean_object* v___x_2230_, lean_object* v___x_2231_, lean_object* v___x_2232_, uint8_t v___x_2233_, lean_object* v___x_2234_, lean_object* v___x_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___y_2256_; uint8_t v___y_2257_; 
v___x_2246_ = lean_obj_once(&l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1, &l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1_once, _init_l_Lean_Elab_Tactic_BVDecide_BVCheck_evalBvCheck___closed__1);
v___x_2247_ = lean_box(0);
v___x_2248_ = lean_mk_array(v___x_2230_, v___x_2247_);
lean_inc(v___x_2231_);
v___x_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2231_);
lean_ctor_set(v___x_2249_, 1, v___x_2248_);
lean_inc_ref_n(v___x_2249_, 8);
v___x_2250_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2249_);
lean_ctor_set(v___x_2250_, 1, v___x_2249_);
lean_ctor_set(v___x_2250_, 2, v___x_2249_);
lean_ctor_set(v___x_2250_, 3, v___x_2249_);
v___x_2251_ = lean_mk_empty_array_with_capacity(v___x_2231_);
v___x_2252_ = lean_mk_empty_array_with_capacity(v___x_2231_);
lean_dec(v___x_2231_);
lean_inc_ref(v___x_2252_);
v___x_2253_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2249_);
lean_ctor_set(v___x_2253_, 1, v___x_2249_);
lean_ctor_set(v___x_2253_, 2, v___x_2249_);
lean_ctor_set(v___x_2253_, 3, v___x_2249_);
lean_ctor_set(v___x_2253_, 4, v___x_2252_);
lean_ctor_set(v___x_2253_, 5, v___x_2252_);
lean_ctor_set(v___x_2253_, 6, v___x_2249_);
v___x_2254_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2254_, 0, v___x_2246_);
lean_ctor_set(v___x_2254_, 1, v___x_2250_);
lean_ctor_set(v___x_2254_, 2, v___x_2232_);
lean_ctor_set(v___x_2254_, 3, v___x_2251_);
lean_ctor_set(v___x_2254_, 4, v___x_2253_);
lean_ctor_set_uint8(v___x_2254_, sizeof(void*)*5, v___x_2233_);
v___x_2255_ = lean_st_mk_ref(v___x_2254_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_2234_, v___x_2235_, v___x_2255_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_);
v___y_2256_ = _res.v0;
v___y_2257_ = _res.v1;
}
if (v___y_2257_ == 0)
{
lean_object* v___x_2258_; lean_object* v___x_2259_; uint8_t v_tag_2260_; 
v___x_2258_ = lean_st_ref_get(v___x_2255_);
lean_dec(v___x_2255_);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___y_2256_);
lean_ctor_set(v___x_2259_, 1, v___x_2258_);
v_tag_2260_ = 0;
struct lean_results_1 _res = {v___x_2259_, v_tag_2260_};
return _res;
}
else
{
uint8_t v_tag_2261_; 
lean_dec(v___x_2255_);
v_tag_2261_ = 1;
struct lean_results_1 _res = {v___y_2256_, v_tag_2261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___lam__0___boxed(lean_object* v___x_2262_, lean_object* v___x_2263_, lean_object* v___x_2264_, lean_object* v___x_2265_, lean_object* v___x_2266_, lean_object* v___x_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_){
_start:
{
uint8_t v___x_3391__boxed_2278_; lean_object* v_res_2279_; 
v___x_3391__boxed_2278_ = lean_unbox(v___x_2265_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___lam__0(v___x_2262_, v___x_2263_, v___x_2264_, v___x_3391__boxed_2278_, v___x_2266_, v___x_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
v_res_2279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2279_, 0, _res.v0);
}
lean_dec(v___y_2276_);
lean_dec_ref(v___y_2275_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
lean_dec(v___y_2272_);
lean_dec_ref(v___y_2271_);
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
lean_dec(v___y_2268_);
lean_dec_ref(v___x_2267_);
lean_dec(v___x_2266_);
return v_res_2279_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_keys_2280_, lean_object* v_k_2281_, uint8_t v_miss_2282_, size_t v_i_2283_){
_start:
{
size_t v___x_2284_; uint8_t v___x_2285_; 
v___x_2284_ = lean_array_size(v_keys_2280_);
v___x_2285_ = lean_usize_dec_lt(v_i_2283_, v___x_2284_);
if (v___x_2285_ == 0)
{
return v_miss_2282_;
}
else
{
lean_object* v_key_2286_; uint8_t v___x_2287_; 
v_key_2286_ = lean_array_uget_borrowed(v_keys_2280_, v_i_2283_);
v___x_2287_ = l_Lean_instBEqMVarId_beq(v_k_2281_, v_key_2286_);
if (v___x_2287_ == 0)
{
size_t v___x_2288_; size_t v___x_2289_; 
v___x_2288_ = ((size_t)1ULL);
v___x_2289_ = lean_usize_add(v_i_2283_, v___x_2288_);
v_i_2283_ = v___x_2289_;
goto _start;
}
else
{
return v___x_2287_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_keys_2291_, lean_object* v_k_2292_, lean_object* v_miss_2293_, lean_object* v_i_2294_){
_start:
{
uint8_t v_miss_boxed_2295_; size_t v_i_boxed_2296_; uint8_t v_res_2297_; lean_object* v_r_2298_; 
v_miss_boxed_2295_ = lean_unbox(v_miss_2293_);
v_i_boxed_2296_ = lean_unbox_usize(v_i_2294_);
lean_dec(v_i_2294_);
v_res_2297_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_2291_, v_k_2292_, v_miss_boxed_2295_, v_i_boxed_2296_);
lean_dec(v_k_2292_);
lean_dec_ref(v_keys_2291_);
v_r_2298_ = lean_box(v_res_2297_);
return v_r_2298_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg(lean_object* v_x_2299_, size_t v_x_2300_, lean_object* v_x_2301_){
_start:
{
if (lean_ptr_tag(v_x_2299_) == 0)
{
lean_object* v_es_2302_; lean_object* v___x_2303_; size_t v___x_2304_; size_t v___x_2305_; lean_object* v_j_2306_; lean_object* v___x_2307_; 
v_es_2302_ = lean_ctor_get(v_x_2299_, 0);
v___x_2303_ = lean_box(2);
v___x_2304_ = ((size_t)31ULL);
v___x_2305_ = lean_usize_land(v_x_2300_, v___x_2304_);
v_j_2306_ = lean_usize_to_nat(v___x_2305_);
v___x_2307_ = lean_array_get_borrowed(v___x_2303_, v_es_2302_, v_j_2306_);
lean_dec(v_j_2306_);
switch(lean_obj_tag(v___x_2307_))
{
case 0:
{
lean_object* v_key_2308_; uint8_t v___x_2309_; 
v_key_2308_ = lean_ctor_get(v___x_2307_, 0);
v___x_2309_ = l_Lean_instBEqMVarId_beq(v_x_2301_, v_key_2308_);
return v___x_2309_;
}
case 1:
{
lean_object* v_node_2310_; size_t v___x_2311_; size_t v___x_2312_; 
v_node_2310_ = lean_ctor_get(v___x_2307_, 0);
v___x_2311_ = ((size_t)5ULL);
v___x_2312_ = lean_usize_shift_right(v_x_2300_, v___x_2311_);
v_x_2299_ = v_node_2310_;
v_x_2300_ = v___x_2312_;
goto _start;
}
case 2:
{
uint8_t v___x_2314_; 
v___x_2314_ = 0;
return v___x_2314_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2315_; uint8_t v___x_2316_; size_t v_i_2317_; uint8_t v___x_2318_; 
v_ks_2315_ = lean_ctor_get(v_x_2299_, 0);
v___x_2316_ = 0;
v_i_2317_ = ((size_t)0ULL);
v___x_2318_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg(v_ks_2315_, v_x_2301_, v___x_2316_, v_i_2317_);
return v___x_2318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_2319_, lean_object* v_x_2320_, lean_object* v_x_2321_){
_start:
{
size_t v_x_3483__boxed_2322_; uint8_t v_res_2323_; lean_object* v_r_2324_; 
v_x_3483__boxed_2322_ = lean_unbox_usize(v_x_2320_);
lean_dec(v_x_2320_);
v_res_2323_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg(v_x_2319_, v_x_3483__boxed_2322_, v_x_2321_);
lean_dec(v_x_2321_);
lean_dec_ref(v_x_2319_);
v_r_2324_ = lean_box(v_res_2323_);
return v_r_2324_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg(lean_object* v_x_2325_, lean_object* v_x_2326_){
_start:
{
uint64_t v___x_2327_; size_t v___x_2328_; uint8_t v___x_2329_; 
v___x_2327_ = l_Lean_instHashableMVarId_hash(v_x_2326_);
v___x_2328_ = lean_uint64_to_usize(v___x_2327_);
v___x_2329_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg(v_x_2325_, v___x_2328_, v_x_2326_);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg___boxed(lean_object* v_x_2330_, lean_object* v_x_2331_){
_start:
{
uint8_t v_res_2332_; lean_object* v_r_2333_; 
v_res_2332_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg(v_x_2330_, v_x_2331_);
lean_dec(v_x_2331_);
lean_dec_ref(v_x_2330_);
v_r_2333_ = lean_box(v_res_2332_);
return v_r_2333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg(lean_object* v_mvarId_2334_, lean_object* v___y_2335_){
_start:
{
lean_object* v___x_2337_; lean_object* v_mctx_2338_; lean_object* v_eAssignment_2339_; uint8_t v___x_2340_; uint8_t v_tag_2341_; lean_object* v___x_2342_; 
v___x_2337_ = lean_st_ref_get(v___y_2335_);
v_mctx_2338_ = lean_ctor_get(v___x_2337_, 0);
lean_inc_ref(v_mctx_2338_);
lean_dec(v___x_2337_);
v_eAssignment_2339_ = lean_ctor_get(v_mctx_2338_, 8);
lean_inc_ref(v_eAssignment_2339_);
lean_dec_ref(v_mctx_2338_);
v___x_2340_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg(v_eAssignment_2339_, v_mvarId_2334_);
lean_dec_ref(v_eAssignment_2339_);
v_tag_2341_ = 0;
v___x_2342_ = lean_box(v___x_2340_);
struct lean_results_1 _res = {v___x_2342_, v_tag_2341_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg___boxed(lean_object* v_mvarId_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_){
_start:
{
lean_object* v_res_2346_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg(v_mvarId_2343_, v___y_2344_);
v_res_2346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2346_, 0, _res.v0);
}
lean_dec(v___y_2344_);
lean_dec(v_mvarId_2343_);
return v_res_2346_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__1(size_t v_sz_2347_, size_t v_i_2348_, lean_object* v_bs_2349_){
_start:
{
uint8_t v___x_2350_; 
v___x_2350_ = lean_usize_dec_lt(v_i_2348_, v_sz_2347_);
if (v___x_2350_ == 0)
{
return v_bs_2349_;
}
else
{
lean_object* v_v_2351_; lean_object* v_name_2352_; lean_object* v_type_2353_; lean_object* v_value_2354_; lean_object* v___x_2355_; lean_object* v_bs_x27_2356_; uint8_t v___x_2357_; uint8_t v___x_2358_; lean_object* v___x_2359_; size_t v___x_2360_; size_t v___x_2361_; lean_object* v___x_2362_; 
v_v_2351_ = lean_array_uget_borrowed(v_bs_2349_, v_i_2348_);
v_name_2352_ = lean_ctor_get(v_v_2351_, 0);
lean_inc(v_name_2352_);
v_type_2353_ = lean_ctor_get(v_v_2351_, 1);
lean_inc_ref(v_type_2353_);
v_value_2354_ = lean_ctor_get(v_v_2351_, 2);
lean_inc_ref(v_value_2354_);
v___x_2355_ = lean_unsigned_to_nat(0u);
v_bs_x27_2356_ = lean_array_uset(v_bs_2349_, v_i_2348_, v___x_2355_);
v___x_2357_ = 0;
v___x_2358_ = 0;
v___x_2359_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_2359_, 0, v_name_2352_);
lean_ctor_set(v___x_2359_, 1, v_type_2353_);
lean_ctor_set(v___x_2359_, 2, v_value_2354_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*3, v___x_2357_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*3 + 1, v___x_2358_);
v___x_2360_ = ((size_t)1ULL);
v___x_2361_ = lean_usize_add(v_i_2348_, v___x_2360_);
v___x_2362_ = lean_array_uset(v_bs_x27_2356_, v_i_2348_, v___x_2359_);
v_i_2348_ = v___x_2361_;
v_bs_2349_ = v___x_2362_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__1___boxed(lean_object* v_sz_2364_, lean_object* v_i_2365_, lean_object* v_bs_2366_){
_start:
{
size_t v_sz_boxed_2367_; size_t v_i_boxed_2368_; lean_object* v_res_2369_; 
v_sz_boxed_2367_ = lean_unbox_usize(v_sz_2364_);
lean_dec(v_sz_2364_);
v_i_boxed_2368_ = lean_unbox_usize(v_i_2365_);
lean_dec(v_i_2365_);
v_res_2369_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__1(v_sz_boxed_2367_, v_i_boxed_2368_, v_bs_2366_);
return v_res_2369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_BVDecide_evalBVNormalize(lean_object* v_x_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_){
_start:
{
lean_object* v___x_2385_; uint8_t v___x_2386_; 
v___x_2385_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0));
lean_inc(v_x_2375_);
v___x_2386_ = l_Lean_Syntax_isOfKind(v_x_2375_, v___x_2385_);
if (v___x_2386_ == 0)
{
lean_dec(v_x_2375_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2389_ = lean_unsigned_to_nat(1u);
v___x_2390_ = l_Lean_Syntax_getArg(v_x_2375_, v___x_2389_);
v___x_2391_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__5));
lean_inc(v___x_2390_);
v___x_2392_ = l_Lean_Syntax_isOfKind(v___x_2390_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_dec(v___x_2390_);
lean_dec(v_x_2375_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_2395_; lean_object* v_types_2397_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v___y_2400_; lean_object* v___y_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___x_2473_; lean_object* v___x_2474_; uint8_t v___x_2475_; 
v___x_2395_ = lean_unsigned_to_nat(0u);
v___x_2473_ = lean_unsigned_to_nat(2u);
v___x_2474_ = l_Lean_Syntax_getArg(v_x_2375_, v___x_2473_);
lean_dec(v_x_2375_);
v___x_2475_ = l_Lean_Syntax_isNone(v___x_2474_);
if (v___x_2475_ == 0)
{
uint8_t v___x_2476_; 
lean_inc(v___x_2474_);
v___x_2476_ = l_Lean_Syntax_matchesNull(v___x_2474_, v___x_2389_);
if (v___x_2476_ == 0)
{
lean_dec(v___x_2474_);
lean_dec(v___x_2390_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v_types_2479_; lean_object* v___x_2480_; uint8_t v___x_2481_; 
v_types_2479_ = l_Lean_Syntax_getArg(v___x_2474_, v___x_2395_);
lean_dec(v___x_2474_);
v___x_2480_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBvDecide___closed__7));
lean_inc(v_types_2479_);
v___x_2481_ = l_Lean_Syntax_isOfKind(v_types_2479_, v___x_2480_);
if (v___x_2481_ == 0)
{
lean_dec(v_types_2479_);
lean_dec(v___x_2390_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_BVDecide_evalBvDecide_spec__0___redArg();
}
else
{
lean_object* v___x_2484_; 
v___x_2484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2484_, 0, v_types_2479_);
v_types_2397_ = v___x_2484_;
v___y_2398_ = v_a_2376_;
v___y_2399_ = v_a_2377_;
v___y_2400_ = v_a_2378_;
v___y_2401_ = v_a_2379_;
v___y_2402_ = v_a_2380_;
v___y_2403_ = v_a_2381_;
v___y_2404_ = v_a_2382_;
v___y_2405_ = v_a_2383_;
goto v___jp_2396_;
}
}
}
else
{
lean_object* v___x_2485_; 
lean_dec(v___x_2474_);
v___x_2485_ = lean_box(0);
v_types_2397_ = v___x_2485_;
v___y_2398_ = v_a_2376_;
v___y_2399_ = v_a_2377_;
v___y_2400_ = v_a_2378_;
v___y_2401_ = v_a_2379_;
v___y_2402_ = v_a_2380_;
v___y_2403_ = v_a_2381_;
v___y_2404_ = v_a_2382_;
v___y_2405_ = v_a_2383_;
goto v___jp_2396_;
}
v___jp_2396_:
{
lean_object* v___y_2406_; uint8_t v___y_2407_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_ensureBvDecide(v___y_2404_, v___y_2405_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
lean_object* v___x_2408_; uint8_t v___x_2409_; lean_object* v___x_2410_; uint8_t v___x_2411_; lean_object* v___x_2412_; uint8_t v___x_2413_; lean_object* v___x_2414_; lean_object* v___y_2415_; uint8_t v___y_2416_; 
lean_dec(v___y_2406_);
v___x_2408_ = lean_unsigned_to_nat(10u);
v___x_2409_ = 0;
v___x_2410_ = lean_unsigned_to_nat(100000u);
v___x_2411_ = 0;
v___x_2412_ = lean_unsigned_to_nat(1000u);
v___x_2413_ = 1;
v___x_2414_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v___x_2414_, 0, v___x_2408_);
lean_ctor_set(v___x_2414_, 1, v___x_2410_);
lean_ctor_set(v___x_2414_, 2, v___x_2412_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 1, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 2, v___x_2409_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 3, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 4, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 5, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 6, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 7, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 8, v___x_2409_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 9, v___x_2409_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 10, v___x_2411_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 11, v___x_2409_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 12, v___x_2409_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 13, v___x_2413_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 14, v___x_2392_);
lean_ctor_set_uint8(v___x_2414_, sizeof(void*)*3 + 15, v___x_2392_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(v___x_2390_, v___x_2414_, v___x_2392_, v___y_2398_, v___y_2404_, v___y_2405_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
if (v___y_2416_ == 0)
{
lean_object* v___y_2417_; uint8_t v___y_2418_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(v_types_2397_, v___y_2415_, v___y_2404_, v___y_2405_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_object* v___y_2419_; uint8_t v___y_2420_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2399_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v___y_2419_ = _res.v0;
v___y_2420_ = _res.v1;
}
if (v___y_2420_ == 0)
{
lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; 
v___x_2421_ = lean_unsigned_to_nat(1024u);
v___x_2422_ = lean_unsigned_to_nat(9u);
v___x_2423_ = lean_unsigned_to_nat(5u);
v___x_2424_ = lean_unsigned_to_nat(8u);
v___x_2425_ = lean_unsigned_to_nat(50u);
v___x_2426_ = lean_unsigned_to_nat(10000u);
v___x_2427_ = lean_unsigned_to_nat(16u);
v___x_2428_ = lean_unsigned_to_nat(1048576u);
v___x_2429_ = lean_box(0);
v___x_2430_ = lean_alloc_ctor(0, 19, 35);
lean_ctor_set(v___x_2430_, 0, v___x_2421_);
lean_ctor_set(v___x_2430_, 1, v___x_2422_);
lean_ctor_set(v___x_2430_, 2, v___x_2423_);
lean_ctor_set(v___x_2430_, 3, v___x_2424_);
lean_ctor_set(v___x_2430_, 4, v___x_2424_);
lean_ctor_set(v___x_2430_, 5, v___x_2412_);
lean_ctor_set(v___x_2430_, 6, v___x_2412_);
lean_ctor_set(v___x_2430_, 7, v___x_2425_);
lean_ctor_set(v___x_2430_, 8, v___x_2395_);
lean_ctor_set(v___x_2430_, 9, v___x_2410_);
lean_ctor_set(v___x_2430_, 10, v___x_2421_);
lean_ctor_set(v___x_2430_, 11, v___x_2426_);
lean_ctor_set(v___x_2430_, 12, v___x_2424_);
lean_ctor_set(v___x_2430_, 13, v___x_2427_);
lean_ctor_set(v___x_2430_, 14, v___x_2412_);
lean_ctor_set(v___x_2430_, 15, v___x_2428_);
lean_ctor_set(v___x_2430_, 16, v___x_2408_);
lean_ctor_set(v___x_2430_, 17, v___x_2425_);
lean_ctor_set(v___x_2430_, 18, v___x_2429_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 1, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 2, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 3, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 4, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 5, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 6, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 7, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 8, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 9, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 10, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 11, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 12, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 13, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 14, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 15, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 16, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 17, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 18, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 19, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 20, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 21, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 22, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 23, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 24, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 25, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 26, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 27, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 28, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 29, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 30, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 31, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 32, v___x_2409_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 33, v___x_2392_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*19 + 34, v___x_2392_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_2430_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
if (v___y_2432_ == 0)
{
lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___f_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; 
v___x_2433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2433_, 0, v___y_2417_);
v___x_2434_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v___x_2433_, v___y_2415_, v___x_2429_);
v___x_2435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2435_, 0, v___y_2419_);
v___x_2436_ = lean_box(v___x_2409_);
v___f_2437_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___lam__0___boxed), 16, 6);
lean_closure_set(v___f_2437_, 0, v___x_2427_);
lean_closure_set(v___f_2437_, 1, v___x_2395_);
lean_closure_set(v___f_2437_, 2, v___x_2435_);
lean_closure_set(v___f_2437_, 3, v___x_2436_);
lean_closure_set(v___f_2437_, 4, v___x_2429_);
lean_closure_set(v___f_2437_, 5, v___x_2434_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_GrindM_run___redArg(v___f_2437_, v___y_2431_, v___x_2429_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
if (v___y_2439_ == 0)
{
lean_object* v_snd_2440_; lean_object* v_target_2441_; lean_object* v_hypotheses_2442_; lean_object* v___x_2443_; lean_object* v___y_2444_; uint8_t v___y_2445_; uint8_t v___x_2446_; 
v_snd_2440_ = lean_ctor_get(v___y_2438_, 1);
lean_inc(v_snd_2440_);
lean_dec(v___y_2438_);
v_target_2441_ = lean_ctor_get(v_snd_2440_, 2);
lean_inc_ref(v_target_2441_);
v_hypotheses_2442_ = lean_ctor_get(v_snd_2440_, 3);
lean_inc_ref(v_hypotheses_2442_);
lean_dec(v_snd_2440_);
v___x_2443_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_2441_);
lean_dec_ref(v_target_2441_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg(v___x_2443_, v___y_2403_);
v___y_2444_ = _res.v0;
v___y_2445_ = _res.v1;
}
v___x_2446_ = lean_unbox(v___y_2444_);
lean_dec(v___y_2444_);
if (v___x_2446_ == 0)
{
size_t v_sz_2447_; size_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___y_2450_; uint8_t v___y_2451_; 
v_sz_2447_ = lean_array_size(v_hypotheses_2442_);
v___x_2448_ = ((size_t)0ULL);
v___x_2449_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__1(v_sz_2447_, v___x_2448_, v_hypotheses_2442_);
{
struct lean_results_1 _res = l_Lean_MVarId_assertHypotheses(v___x_2443_, v___x_2449_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
if (v___y_2451_ == 0)
{
lean_object* v_snd_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2462_; 
v_snd_2452_ = lean_ctor_get(v___y_2450_, 1);
v_isSharedCheck_2462_ = !lean_is_exclusive(v___y_2450_);
if (v_isSharedCheck_2462_ == 0)
{
lean_object* v_unused_2463_; 
v_unused_2463_ = lean_ctor_get(v___y_2450_, 0);
lean_dec(v_unused_2463_);
v___x_2454_ = v___y_2450_;
v_isShared_2455_ = v_isSharedCheck_2462_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_snd_2452_);
lean_dec(v___y_2450_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2462_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v___x_2456_; lean_object* v___x_2458_; 
v___x_2456_ = lean_box(0);
if (v_isShared_2455_ == 0)
{
lean_ctor_set_tag(v___x_2454_, 1);
lean_ctor_set(v___x_2454_, 1, v___x_2456_);
lean_ctor_set(v___x_2454_, 0, v_snd_2452_);
v___x_2458_ = v___x_2454_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v_snd_2452_);
lean_ctor_set(v_reuseFailAlloc_2461_, 1, v___x_2456_);
v___x_2458_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2458_, v___y_2399_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
}
}
}
else
{
uint8_t v_tag_2464_; 
v_tag_2464_ = 1;
struct lean_results_1 _res = {v___y_2450_, v_tag_2464_};
return _res;
}
}
else
{
lean_object* v___x_2465_; 
lean_dec(v___x_2443_);
lean_dec_ref(v_hypotheses_2442_);
v___x_2465_ = lean_box(0);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2465_, v___y_2399_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
}
}
else
{
uint8_t v_tag_2468_; 
v_tag_2468_ = 1;
struct lean_results_1 _res = {v___y_2438_, v_tag_2468_};
return _res;
}
}
else
{
uint8_t v_tag_2469_; 
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2415_);
v_tag_2469_ = 1;
struct lean_results_1 _res = {v___y_2431_, v_tag_2469_};
return _res;
}
}
else
{
uint8_t v_tag_2470_; 
lean_dec(v___y_2417_);
lean_dec(v___y_2415_);
v_tag_2470_ = 1;
struct lean_results_1 _res = {v___y_2419_, v_tag_2470_};
return _res;
}
}
else
{
uint8_t v_tag_2471_; 
lean_dec(v___y_2415_);
v_tag_2471_ = 1;
struct lean_results_1 _res = {v___y_2417_, v_tag_2471_};
return _res;
}
}
else
{
uint8_t v_tag_2472_; 
lean_dec(v_types_2397_);
v_tag_2472_ = 1;
struct lean_results_1 _res = {v___y_2415_, v_tag_2472_};
return _res;
}
}
else
{
lean_dec(v_types_2397_);
lean_dec(v___x_2390_);
struct lean_results_1 _res = {v___y_2406_, v___y_2407_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___boxed(lean_object* v_x_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_){
_start:
{
lean_object* v_res_2496_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_BVDecide_evalBVNormalize(v_x_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_, v_a_2494_);
v_res_2496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2496_, 0, _res.v0);
}
lean_dec(v_a_2494_);
lean_dec_ref(v_a_2493_);
lean_dec(v_a_2492_);
lean_dec_ref(v_a_2491_);
lean_dec(v_a_2490_);
lean_dec_ref(v_a_2489_);
lean_dec(v_a_2488_);
lean_dec_ref(v_a_2487_);
return v_res_2496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0(lean_object* v_mvarId_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___redArg(v_mvarId_2497_, v___y_2503_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0___boxed(lean_object* v_mvarId_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
lean_object* v_res_2519_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0(v_mvarId_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_);
v_res_2519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2519_, 0, _res.v0);
}
lean_dec(v___y_2517_);
lean_dec_ref(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec_ref(v___y_2510_);
lean_dec(v_mvarId_2509_);
return v_res_2519_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0(lean_object* v_00_u03b2_2520_, lean_object* v_x_2521_, lean_object* v_x_2522_){
_start:
{
uint8_t v___x_2523_; 
v___x_2523_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___redArg(v_x_2521_, v_x_2522_);
return v___x_2523_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2524_, lean_object* v_x_2525_, lean_object* v_x_2526_){
_start:
{
uint8_t v_res_2527_; lean_object* v_r_2528_; 
v_res_2527_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0(v_00_u03b2_2524_, v_x_2525_, v_x_2526_);
lean_dec(v_x_2526_);
lean_dec_ref(v_x_2525_);
v_r_2528_ = lean_box(v_res_2527_);
return v_r_2528_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2529_, lean_object* v_x_2530_, size_t v_x_2531_, lean_object* v_x_2532_){
_start:
{
uint8_t v___x_2533_; 
v___x_2533_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___redArg(v_x_2530_, v_x_2531_, v_x_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2534_, lean_object* v_x_2535_, lean_object* v_x_2536_, lean_object* v_x_2537_){
_start:
{
size_t v_x_3874__boxed_2538_; uint8_t v_res_2539_; lean_object* v_r_2540_; 
v_x_3874__boxed_2538_ = lean_unbox_usize(v_x_2536_);
lean_dec(v_x_2536_);
v_res_2539_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1(v_00_u03b2_2534_, v_x_2535_, v_x_3874__boxed_2538_, v_x_2537_);
lean_dec(v_x_2537_);
lean_dec_ref(v_x_2535_);
v_r_2540_ = lean_box(v_res_2539_);
return v_r_2540_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2541_, lean_object* v_keys_2542_, lean_object* v_vals_2543_, lean_object* v_heq_2544_, lean_object* v_k_2545_, uint8_t v_miss_2546_, size_t v_i_2547_){
_start:
{
uint8_t v___x_2548_; 
v___x_2548_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_2542_, v_k_2545_, v_miss_2546_, v_i_2547_);
return v___x_2548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2549_, lean_object* v_keys_2550_, lean_object* v_vals_2551_, lean_object* v_heq_2552_, lean_object* v_k_2553_, lean_object* v_miss_2554_, lean_object* v_i_2555_){
_start:
{
uint8_t v_miss_boxed_2556_; size_t v_i_boxed_2557_; uint8_t v_res_2558_; lean_object* v_r_2559_; 
v_miss_boxed_2556_ = lean_unbox(v_miss_2554_);
v_i_boxed_2557_ = lean_unbox_usize(v_i_2555_);
lean_dec(v_i_2555_);
v_res_2558_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_BVDecide_evalBVNormalize_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_2549_, v_keys_2550_, v_vals_2551_, v_heq_2552_, v_k_2553_, v_miss_boxed_2556_, v_i_boxed_2557_);
lean_dec(v_k_2553_);
lean_dec_ref(v_vals_2551_);
lean_dec_ref(v_keys_2550_);
v_r_2559_ = lean_box(v_res_2558_);
return v_r_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1(){
_start:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2568_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_2569_ = ((lean_object*)(l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___closed__0));
v___x_2570_ = ((lean_object*)(l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___closed__1));
v___x_2571_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_BVDecide_evalBVNormalize___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2568_, v___x_2569_, v___x_2570_, v___x_2571_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___boxed(lean_object* v_a_2574_){
_start:
{
lean_object* v_res_2575_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1();
v_res_2575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2575_, 0, _res.v0);
}
return v_res_2575_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_BVDecide(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvDecide___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvDecide__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvTraceTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvTraceTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBvCheckTactic___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBvCheckTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_BVDecide_0__Lean_Elab_Tactic_BVDecide_evalBVNormalize___regBuiltin_Lean_Elab_Tactic_BVDecide_evalBVNormalize__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_BVDecide(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_BVDecide(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_LRAT_Trim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_BVDecide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_BVDecide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_BVDecide(builtin);
}
#ifdef __cplusplus
}
#endif
