// Lean compiler output
// Module: Lean.Elab.Tactic.RenameInaccessibles
// Imports: public import Lean.Elab.Term import Lean.Elab.Binders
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getAt_x3f(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
uint8_t l_Lean_MacroScopesView_equalScope(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Elab_InfoTree_substitute(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
extern lean_object* l_Lean_instInhabitedFileMap_default;
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_local_ctx_num_indices(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_renameInaccessibles___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_renameInaccessibles___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11_spec__14(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(37, 194, 68, 106, 254, 181, 31, 191)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__3_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__20___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_renameInaccessibles___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_renameInaccessibles___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_renameInaccessibles___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_renameInaccessibles___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_renameInaccessibles___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_renameInaccessibles___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "too many variable names provided"};
static const lean_object* l_Lean_Elab_Tactic_renameInaccessibles___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_renameInaccessibles___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_renameInaccessibles___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_renameInaccessibles___closed__3;
static const lean_ctor_object l_Lean_Elab_Tactic_renameInaccessibles___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_renameInaccessibles___boxed__const__1 = (const lean_object*)&l_Lean_Elab_Tactic_renameInaccessibles___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_renameInaccessibles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_renameInaccessibles___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___lam__0(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_3_);
lean_inc_ref(v___y_2_);
v___x_9_ = lean_apply_7(v_x_1_, v___y_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___lam__0___boxed(lean_object* v_x_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___lam__0(v_x_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_12_);
lean_dec_ref(v___y_11_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg(lean_object* v_mvarId_19_, lean_object* v_x_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v___f_28_; lean_object* v___y_29_; uint8_t v___y_30_; 
lean_inc(v___y_22_);
lean_inc_ref(v___y_21_);
v___f_28_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_28_, 0, v_x_20_);
lean_closure_set(v___f_28_, 1, v___y_21_);
lean_closure_set(v___f_28_, 2, v___y_22_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_19_, v___f_28_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v___y_29_ = _res.v0;
v___y_30_ = _res.v1;
}
if (v___y_30_ == 0)
{
struct lean_results_1 _res = {v___y_29_, v___y_30_};
return _res;
}
else
{
uint8_t v_tag_31_; 
v_tag_31_ = 1;
struct lean_results_1 _res = {v___y_29_, v_tag_31_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg___boxed(lean_object* v_mvarId_32_, lean_object* v_x_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg(v_mvarId_32_, v_x_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1(lean_object* v_00_u03b1_42_, lean_object* v_mvarId_43_, lean_object* v_x_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___redArg(v_mvarId_43_, v_x_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___boxed(lean_object* v_00_u03b1_54_, lean_object* v_mvarId_55_, lean_object* v_x_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1(v_00_u03b1_54_, v_mvarId_55_, v_x_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__0(lean_object* v_as_65_, size_t v_sz_66_, size_t v_i_67_, lean_object* v_b_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
uint8_t v___x_76_; 
v___x_76_ = lean_usize_dec_lt(v_i_67_, v_sz_66_);
if (v___x_76_ == 0)
{
uint8_t v_tag_77_; 
v_tag_77_ = 0;
struct lean_results_1 _res = {v_b_68_, v_tag_77_};
return _res;
}
else
{
lean_object* v_a_78_; lean_object* v_fst_79_; lean_object* v_snd_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___y_83_; uint8_t v___y_84_; 
v_a_78_ = lean_array_uget_borrowed(v_as_65_, v_i_67_);
v_fst_79_ = lean_ctor_get(v_a_78_, 0);
v_snd_80_ = lean_ctor_get(v_a_78_, 1);
v___x_81_ = lean_box(0);
lean_inc(v_fst_79_);
v___x_82_ = l_Lean_mkFVar(v_fst_79_);
lean_inc(v_snd_80_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_snd_80_, v___x_82_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
if (v___y_84_ == 0)
{
size_t v___x_85_; size_t v___x_86_; 
lean_dec(v___y_83_);
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_add(v_i_67_, v___x_85_);
v_i_67_ = v___x_86_;
v_b_68_ = v___x_81_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_83_, v___y_84_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__0___boxed(lean_object* v_as_89_, lean_object* v_sz_90_, lean_object* v_i_91_, lean_object* v_b_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
size_t v_sz_boxed_100_; size_t v_i_boxed_101_; lean_object* v_res_102_; 
v_sz_boxed_100_ = lean_unbox_usize(v_sz_90_);
lean_dec(v_sz_90_);
v_i_boxed_101_ = lean_unbox_usize(v_i_91_);
lean_dec(v_i_91_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__0(v_as_89_, v_sz_boxed_100_, v_i_boxed_101_, v_b_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec_ref(v_as_89_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_renameInaccessibles___lam__0(lean_object* v_fst_103_, size_t v_sz_104_, size_t v___x_105_, lean_object* v___x_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v___y_114_; uint8_t v___y_115_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__0(v_fst_103_, v_sz_104_, v___x_105_, v___x_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
uint8_t v_tag_116_; 
lean_dec(v___y_114_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_106_, v_tag_116_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_114_, v___y_115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_renameInaccessibles___lam__0___boxed(lean_object* v_fst_117_, lean_object* v_sz_118_, lean_object* v___x_119_, lean_object* v___x_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
size_t v_sz_boxed_128_; size_t v___x_17123__boxed_129_; lean_object* v_res_130_; 
v_sz_boxed_128_ = lean_unbox_usize(v_sz_118_);
lean_dec(v_sz_118_);
v___x_17123__boxed_129_ = lean_unbox_usize(v___x_119_);
lean_dec(v___x_119_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_renameInaccessibles___lam__0(v_fst_117_, v_sz_boxed_128_, v___x_17123__boxed_129_, v___x_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
lean_dec(v_fst_117_);
return v_res_130_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = lean_unsigned_to_nat(32u);
v___x_132_ = lean_mk_empty_array_with_capacity(v___x_131_);
v___x_133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
return v___x_133_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__1(void){
_start:
{
size_t v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_134_ = ((size_t)5ULL);
v___x_135_ = lean_unsigned_to_nat(0u);
v___x_136_ = lean_unsigned_to_nat(32u);
v___x_137_ = lean_mk_empty_array_with_capacity(v___x_136_);
v___x_138_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__0);
v___x_139_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_139_, 0, v___x_138_);
lean_ctor_set(v___x_139_, 1, v___x_137_);
lean_ctor_set(v___x_139_, 2, v___x_135_);
lean_ctor_set(v___x_139_, 3, v___x_135_);
lean_ctor_set_usize(v___x_139_, 4, v___x_134_);
return v___x_139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg(lean_object* v___y_140_){
_start:
{
lean_object* v___x_142_; lean_object* v_infoState_143_; lean_object* v_trees_144_; lean_object* v___x_145_; lean_object* v_infoState_146_; lean_object* v_env_147_; lean_object* v_nextMacroScope_148_; lean_object* v_ngen_149_; lean_object* v_auxDeclNGen_150_; lean_object* v_traceState_151_; lean_object* v_cache_152_; lean_object* v_recordedDeps_153_; lean_object* v_messages_154_; lean_object* v_snapshotTasks_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_176_; 
v___x_142_ = lean_st_ref_get(v___y_140_);
v_infoState_143_ = lean_ctor_get(v___x_142_, 8);
lean_inc_ref(v_infoState_143_);
lean_dec(v___x_142_);
v_trees_144_ = lean_ctor_get(v_infoState_143_, 2);
lean_inc_ref(v_trees_144_);
lean_dec_ref(v_infoState_143_);
v___x_145_ = lean_st_ref_take(v___y_140_);
v_infoState_146_ = lean_ctor_get(v___x_145_, 8);
v_env_147_ = lean_ctor_get(v___x_145_, 0);
v_nextMacroScope_148_ = lean_ctor_get(v___x_145_, 1);
v_ngen_149_ = lean_ctor_get(v___x_145_, 2);
v_auxDeclNGen_150_ = lean_ctor_get(v___x_145_, 3);
v_traceState_151_ = lean_ctor_get(v___x_145_, 4);
v_cache_152_ = lean_ctor_get(v___x_145_, 5);
v_recordedDeps_153_ = lean_ctor_get(v___x_145_, 6);
v_messages_154_ = lean_ctor_get(v___x_145_, 7);
v_snapshotTasks_155_ = lean_ctor_get(v___x_145_, 9);
v_isSharedCheck_176_ = !lean_is_exclusive(v___x_145_);
if (v_isSharedCheck_176_ == 0)
{
v___x_157_ = v___x_145_;
v_isShared_158_ = v_isSharedCheck_176_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_snapshotTasks_155_);
lean_inc(v_infoState_146_);
lean_inc(v_messages_154_);
lean_inc(v_recordedDeps_153_);
lean_inc(v_cache_152_);
lean_inc(v_traceState_151_);
lean_inc(v_auxDeclNGen_150_);
lean_inc(v_ngen_149_);
lean_inc(v_nextMacroScope_148_);
lean_inc(v_env_147_);
lean_dec(v___x_145_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_176_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
uint8_t v_enabled_159_; lean_object* v_assignment_160_; lean_object* v_lazyAssignment_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_174_; 
v_enabled_159_ = lean_ctor_get_uint8(v_infoState_146_, sizeof(void*)*3);
v_assignment_160_ = lean_ctor_get(v_infoState_146_, 0);
v_lazyAssignment_161_ = lean_ctor_get(v_infoState_146_, 1);
v_isSharedCheck_174_ = !lean_is_exclusive(v_infoState_146_);
if (v_isSharedCheck_174_ == 0)
{
lean_object* v_unused_175_; 
v_unused_175_ = lean_ctor_get(v_infoState_146_, 2);
lean_dec(v_unused_175_);
v___x_163_ = v_infoState_146_;
v_isShared_164_ = v_isSharedCheck_174_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_lazyAssignment_161_);
lean_inc(v_assignment_160_);
lean_dec(v_infoState_146_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_174_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_165_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___closed__1);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 2, v___x_165_);
v___x_167_ = v___x_163_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_assignment_160_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_lazyAssignment_161_);
lean_ctor_set(v_reuseFailAlloc_173_, 2, v___x_165_);
lean_ctor_set_uint8(v_reuseFailAlloc_173_, sizeof(void*)*3, v_enabled_159_);
v___x_167_ = v_reuseFailAlloc_173_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
lean_object* v___x_169_; 
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 8, v___x_167_);
v___x_169_ = v___x_157_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v_env_147_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_nextMacroScope_148_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_ngen_149_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_auxDeclNGen_150_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_traceState_151_);
lean_ctor_set(v_reuseFailAlloc_172_, 5, v_cache_152_);
lean_ctor_set(v_reuseFailAlloc_172_, 6, v_recordedDeps_153_);
lean_ctor_set(v_reuseFailAlloc_172_, 7, v_messages_154_);
lean_ctor_set(v_reuseFailAlloc_172_, 8, v___x_167_);
lean_ctor_set(v_reuseFailAlloc_172_, 9, v_snapshotTasks_155_);
v___x_169_ = v_reuseFailAlloc_172_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
v___x_170_ = lean_st_ref_put(v___y_140_, v___x_169_);
v_tag_171_ = 0;
struct lean_results_1 _res = {v_trees_144_, v_tag_171_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg(v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v___y_177_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12(lean_object* v___x_180_, lean_object* v_ctx_x3f_181_, size_t v_sz_182_, size_t v_i_183_, lean_object* v_bs_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_){
_start:
{
uint8_t v___x_192_; 
v___x_192_ = lean_usize_dec_lt(v_i_183_, v_sz_182_);
if (v___x_192_ == 0)
{
uint8_t v_tag_193_; 
lean_dec_ref(v_ctx_x3f_181_);
v_tag_193_ = 0;
struct lean_results_1 _res = {v_bs_184_, v_tag_193_};
return _res;
}
else
{
lean_object* v_assignment_194_; lean_object* v_v_195_; lean_object* v___x_196_; lean_object* v_bs_x27_197_; lean_object* v_a_199_; lean_object* v_tree_205_; lean_object* v___x_206_; 
v_assignment_194_ = lean_ctor_get(v___x_180_, 0);
v_v_195_ = lean_array_uget(v_bs_184_, v_i_183_);
v___x_196_ = lean_unsigned_to_nat(0u);
v_bs_x27_197_ = lean_array_uset(v_bs_184_, v_i_183_, v___x_196_);
v_tree_205_ = l_Lean_Elab_InfoTree_substitute(v_v_195_, v_assignment_194_);
lean_inc_ref(v_ctx_x3f_181_);
lean_inc(v___y_190_);
lean_inc_ref(v___y_189_);
lean_inc(v___y_188_);
lean_inc_ref(v___y_187_);
lean_inc(v___y_186_);
lean_inc_ref(v___y_185_);
v___x_206_ = lean_apply_7(v_ctx_x3f_181_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, lean_box(0));
if (lean_ptr_tag(v___x_206_) == 0)
{
lean_object* v_a_207_; 
v_a_207_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_a_207_);
lean_dec_ref_known(v___x_206_, 1);
if (!lean_is_scalar(v_a_207_))
{
lean_object* v_val_208_; lean_object* v___x_209_; 
v_val_208_ = lean_ctor_get(v_a_207_, 0);
lean_inc(v_val_208_);
lean_dec_ref_known(v_a_207_, 1);
v___x_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_209_, 0, v_val_208_);
lean_ctor_set(v___x_209_, 1, v_tree_205_);
v_a_199_ = v___x_209_;
goto v___jp_198_;
}
else
{
v_a_199_ = v_tree_205_;
goto v___jp_198_;
}
}
else
{
lean_object* v_a_210_; uint8_t v_tag_211_; 
lean_dec_ref(v_tree_205_);
lean_dec_ref(v_bs_x27_197_);
lean_dec_ref(v_ctx_x3f_181_);
v_a_210_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_a_210_);
lean_dec_ref_known(v___x_206_, 1);
v_tag_211_ = 1;
struct lean_results_1 _res = {v_a_210_, v_tag_211_};
return _res;
}
v___jp_198_:
{
size_t v___x_200_; size_t v___x_201_; lean_object* v___x_202_; 
v___x_200_ = ((size_t)1ULL);
v___x_201_ = lean_usize_add(v_i_183_, v___x_200_);
v___x_202_ = lean_array_uset(v_bs_x27_197_, v_i_183_, v_a_199_);
v_i_183_ = v___x_201_;
v_bs_184_ = v___x_202_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12___boxed(lean_object* v___x_212_, lean_object* v_ctx_x3f_213_, lean_object* v_sz_214_, lean_object* v_i_215_, lean_object* v_bs_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
size_t v_sz_boxed_224_; size_t v_i_boxed_225_; lean_object* v_res_226_; 
v_sz_boxed_224_ = lean_unbox_usize(v_sz_214_);
lean_dec(v_sz_214_);
v_i_boxed_225_ = lean_unbox_usize(v_i_215_);
lean_dec(v_i_215_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12(v___x_212_, v_ctx_x3f_213_, v_sz_boxed_224_, v_i_boxed_225_, v_bs_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
v_res_226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_226_, 0, _res.v0);
}
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
lean_dec_ref(v___x_212_);
return v_res_226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11(lean_object* v___x_227_, lean_object* v_ctx_x3f_228_, lean_object* v_x_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
if (lean_ptr_tag(v_x_229_) == 0)
{
lean_object* v_cs_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_250_; 
v_cs_237_ = lean_ctor_get(v_x_229_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_229_);
if (v_isSharedCheck_250_ == 0)
{
v___x_239_ = v_x_229_;
v_isShared_240_ = v_isSharedCheck_250_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_cs_237_);
lean_dec(v_x_229_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_250_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
size_t v_sz_241_; size_t v___x_242_; lean_object* v___y_243_; uint8_t v___y_244_; 
v_sz_241_ = lean_array_size(v_cs_237_);
v___x_242_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11_spec__14(v___x_227_, v_ctx_x3f_228_, v_sz_241_, v___x_242_, v_cs_237_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
if (v___y_244_ == 0)
{
lean_object* v___x_246_; 
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 0, v___y_243_);
v___x_246_ = v___x_239_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___y_243_);
v___x_246_ = v_reuseFailAlloc_248_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
uint8_t v_tag_247_; 
v_tag_247_ = 0;
struct lean_results_1 _res = {v___x_246_, v_tag_247_};
return _res;
}
}
else
{
uint8_t v_tag_249_; 
lean_del_object(v___x_239_);
v_tag_249_ = 1;
struct lean_results_1 _res = {v___y_243_, v_tag_249_};
return _res;
}
}
}
else
{
lean_object* v_vs_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_264_; 
v_vs_251_ = lean_ctor_get(v_x_229_, 0);
v_isSharedCheck_264_ = !lean_is_exclusive(v_x_229_);
if (v_isSharedCheck_264_ == 0)
{
v___x_253_ = v_x_229_;
v_isShared_254_ = v_isSharedCheck_264_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_vs_251_);
lean_dec(v_x_229_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_264_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
size_t v_sz_255_; size_t v___x_256_; lean_object* v___y_257_; uint8_t v___y_258_; 
v_sz_255_ = lean_array_size(v_vs_251_);
v___x_256_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12(v___x_227_, v_ctx_x3f_228_, v_sz_255_, v___x_256_, v_vs_251_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v___y_257_ = _res.v0;
v___y_258_ = _res.v1;
}
if (v___y_258_ == 0)
{
lean_object* v___x_260_; 
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 0, v___y_257_);
v___x_260_ = v___x_253_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___y_257_);
v___x_260_ = v_reuseFailAlloc_262_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
uint8_t v_tag_261_; 
v_tag_261_ = 0;
struct lean_results_1 _res = {v___x_260_, v_tag_261_};
return _res;
}
}
else
{
uint8_t v_tag_263_; 
lean_del_object(v___x_253_);
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_257_, v_tag_263_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11_spec__14(lean_object* v___x_265_, lean_object* v_ctx_x3f_266_, size_t v_sz_267_, size_t v_i_268_, lean_object* v_bs_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
uint8_t v___x_277_; 
v___x_277_ = lean_usize_dec_lt(v_i_268_, v_sz_267_);
if (v___x_277_ == 0)
{
uint8_t v_tag_278_; 
lean_dec_ref(v_ctx_x3f_266_);
v_tag_278_ = 0;
struct lean_results_1 _res = {v_bs_269_, v_tag_278_};
return _res;
}
else
{
lean_object* v_v_279_; lean_object* v___x_280_; lean_object* v_bs_x27_281_; lean_object* v___y_282_; uint8_t v___y_283_; 
v_v_279_ = lean_array_uget(v_bs_269_, v_i_268_);
v___x_280_ = lean_unsigned_to_nat(0u);
v_bs_x27_281_ = lean_array_uset(v_bs_269_, v_i_268_, v___x_280_);
lean_inc_ref(v_ctx_x3f_266_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11(v___x_265_, v_ctx_x3f_266_, v_v_279_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
size_t v___x_284_; size_t v___x_285_; lean_object* v___x_286_; 
v___x_284_ = ((size_t)1ULL);
v___x_285_ = lean_usize_add(v_i_268_, v___x_284_);
v___x_286_ = lean_array_uset(v_bs_x27_281_, v_i_268_, v___y_282_);
v_i_268_ = v___x_285_;
v_bs_269_ = v___x_286_;
goto _start;
}
else
{
uint8_t v_tag_289_; 
lean_dec_ref(v_bs_x27_281_);
lean_dec_ref(v_ctx_x3f_266_);
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_282_, v_tag_289_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11_spec__14___boxed(lean_object* v___x_290_, lean_object* v_ctx_x3f_291_, lean_object* v_sz_292_, lean_object* v_i_293_, lean_object* v_bs_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
size_t v_sz_boxed_302_; size_t v_i_boxed_303_; lean_object* v_res_304_; 
v_sz_boxed_302_ = lean_unbox_usize(v_sz_292_);
lean_dec(v_sz_292_);
v_i_boxed_303_ = lean_unbox_usize(v_i_293_);
lean_dec(v_i_293_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11_spec__14(v___x_290_, v_ctx_x3f_291_, v_sz_boxed_302_, v_i_boxed_303_, v_bs_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
lean_dec(v___y_300_);
lean_dec_ref(v___y_299_);
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec_ref(v___x_290_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11___boxed(lean_object* v___x_305_, lean_object* v_ctx_x3f_306_, lean_object* v_x_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11(v___x_305_, v_ctx_x3f_306_, v_x_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
lean_dec_ref(v___x_305_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6(lean_object* v___x_316_, lean_object* v_ctx_x3f_317_, lean_object* v_t_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_root_326_; lean_object* v_tail_327_; lean_object* v_size_328_; size_t v_shift_329_; lean_object* v_tailOff_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_346_; 
v_root_326_ = lean_ctor_get(v_t_318_, 0);
v_tail_327_ = lean_ctor_get(v_t_318_, 1);
v_size_328_ = lean_ctor_get(v_t_318_, 2);
v_shift_329_ = lean_ctor_get_usize(v_t_318_, 4);
v_tailOff_330_ = lean_ctor_get(v_t_318_, 3);
v_isSharedCheck_346_ = !lean_is_exclusive(v_t_318_);
if (v_isSharedCheck_346_ == 0)
{
v___x_332_ = v_t_318_;
v_isShared_333_ = v_isSharedCheck_346_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_tailOff_330_);
lean_inc(v_size_328_);
lean_inc(v_tail_327_);
lean_inc(v_root_326_);
lean_dec(v_t_318_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_346_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___y_334_; uint8_t v___y_335_; 
lean_inc_ref(v_ctx_x3f_317_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__11(v___x_316_, v_ctx_x3f_317_, v_root_326_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v___y_334_ = _res.v0;
v___y_335_ = _res.v1;
}
if (v___y_335_ == 0)
{
size_t v_sz_336_; size_t v___x_337_; lean_object* v___y_338_; uint8_t v___y_339_; 
v_sz_336_ = lean_array_size(v_tail_327_);
v___x_337_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6_spec__12(v___x_316_, v_ctx_x3f_317_, v_sz_336_, v___x_337_, v_tail_327_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
lean_object* v___x_341_; 
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 1, v___y_338_);
lean_ctor_set(v___x_332_, 0, v___y_334_);
v___x_341_ = v___x_332_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___y_334_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v___y_338_);
lean_ctor_set(v_reuseFailAlloc_343_, 2, v_size_328_);
lean_ctor_set(v_reuseFailAlloc_343_, 3, v_tailOff_330_);
lean_ctor_set_usize(v_reuseFailAlloc_343_, 4, v_shift_329_);
v___x_341_ = v_reuseFailAlloc_343_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
uint8_t v_tag_342_; 
v_tag_342_ = 0;
struct lean_results_1 _res = {v___x_341_, v_tag_342_};
return _res;
}
}
else
{
uint8_t v_tag_344_; 
lean_dec(v___y_334_);
lean_del_object(v___x_332_);
lean_dec(v_tailOff_330_);
lean_dec(v_size_328_);
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_338_, v_tag_344_};
return _res;
}
}
else
{
uint8_t v_tag_345_; 
lean_del_object(v___x_332_);
lean_dec(v_tailOff_330_);
lean_dec(v_size_328_);
lean_dec_ref(v_tail_327_);
lean_dec_ref(v_ctx_x3f_317_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_334_, v_tag_345_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6___boxed(lean_object* v___x_347_, lean_object* v_ctx_x3f_348_, lean_object* v_t_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_res_357_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6(v___x_347_, v_ctx_x3f_348_, v_t_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v_res_357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_357_, 0, _res.v0);
}
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec_ref(v___x_347_);
return v_res_357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0(lean_object* v___y_358_, lean_object* v_ctx_x3f_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v_a_365_, lean_object* v_a_x3f_366_){
_start:
{
lean_object* v___x_368_; lean_object* v_infoState_369_; lean_object* v_trees_370_; lean_object* v___y_371_; uint8_t v___y_372_; 
v___x_368_ = lean_st_ref_get(v___y_358_);
v_infoState_369_ = lean_ctor_get(v___x_368_, 8);
lean_inc_ref(v_infoState_369_);
lean_dec(v___x_368_);
v_trees_370_ = lean_ctor_get(v_infoState_369_, 2);
lean_inc_ref(v_trees_370_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapM___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__6(v_infoState_369_, v_ctx_x3f_359_, v_trees_370_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_358_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
lean_dec_ref(v_infoState_369_);
if (v___y_372_ == 0)
{
lean_object* v___x_373_; lean_object* v_infoState_374_; lean_object* v_env_375_; lean_object* v_nextMacroScope_376_; lean_object* v_ngen_377_; lean_object* v_auxDeclNGen_378_; lean_object* v_traceState_379_; lean_object* v_cache_380_; lean_object* v_recordedDeps_381_; lean_object* v_messages_382_; lean_object* v_snapshotTasks_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_405_; 
v___x_373_ = lean_st_ref_take(v___y_358_);
v_infoState_374_ = lean_ctor_get(v___x_373_, 8);
v_env_375_ = lean_ctor_get(v___x_373_, 0);
v_nextMacroScope_376_ = lean_ctor_get(v___x_373_, 1);
v_ngen_377_ = lean_ctor_get(v___x_373_, 2);
v_auxDeclNGen_378_ = lean_ctor_get(v___x_373_, 3);
v_traceState_379_ = lean_ctor_get(v___x_373_, 4);
v_cache_380_ = lean_ctor_get(v___x_373_, 5);
v_recordedDeps_381_ = lean_ctor_get(v___x_373_, 6);
v_messages_382_ = lean_ctor_get(v___x_373_, 7);
v_snapshotTasks_383_ = lean_ctor_get(v___x_373_, 9);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_373_);
if (v_isSharedCheck_405_ == 0)
{
v___x_385_ = v___x_373_;
v_isShared_386_ = v_isSharedCheck_405_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_snapshotTasks_383_);
lean_inc(v_infoState_374_);
lean_inc(v_messages_382_);
lean_inc(v_recordedDeps_381_);
lean_inc(v_cache_380_);
lean_inc(v_traceState_379_);
lean_inc(v_auxDeclNGen_378_);
lean_inc(v_ngen_377_);
lean_inc(v_nextMacroScope_376_);
lean_inc(v_env_375_);
lean_dec(v___x_373_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_405_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
uint8_t v_enabled_387_; lean_object* v_assignment_388_; lean_object* v_lazyAssignment_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_403_; 
v_enabled_387_ = lean_ctor_get_uint8(v_infoState_374_, sizeof(void*)*3);
v_assignment_388_ = lean_ctor_get(v_infoState_374_, 0);
v_lazyAssignment_389_ = lean_ctor_get(v_infoState_374_, 1);
v_isSharedCheck_403_ = !lean_is_exclusive(v_infoState_374_);
if (v_isSharedCheck_403_ == 0)
{
lean_object* v_unused_404_; 
v_unused_404_ = lean_ctor_get(v_infoState_374_, 2);
lean_dec(v_unused_404_);
v___x_391_ = v_infoState_374_;
v_isShared_392_ = v_isSharedCheck_403_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_lazyAssignment_389_);
lean_inc(v_assignment_388_);
lean_dec(v_infoState_374_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_403_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_396_; 
v___x_393_ = lean_box(0);
v___x_394_ = l_Lean_PersistentArray_append___redArg(v_a_365_, v___y_371_);
lean_dec(v___y_371_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 2, v___x_394_);
v___x_396_ = v___x_391_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_assignment_388_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v_lazyAssignment_389_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v___x_394_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3, v_enabled_387_);
v___x_396_ = v_reuseFailAlloc_402_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_398_; 
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 8, v___x_396_);
v___x_398_ = v___x_385_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_env_375_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_nextMacroScope_376_);
lean_ctor_set(v_reuseFailAlloc_401_, 2, v_ngen_377_);
lean_ctor_set(v_reuseFailAlloc_401_, 3, v_auxDeclNGen_378_);
lean_ctor_set(v_reuseFailAlloc_401_, 4, v_traceState_379_);
lean_ctor_set(v_reuseFailAlloc_401_, 5, v_cache_380_);
lean_ctor_set(v_reuseFailAlloc_401_, 6, v_recordedDeps_381_);
lean_ctor_set(v_reuseFailAlloc_401_, 7, v_messages_382_);
lean_ctor_set(v_reuseFailAlloc_401_, 8, v___x_396_);
lean_ctor_set(v_reuseFailAlloc_401_, 9, v_snapshotTasks_383_);
v___x_398_ = v_reuseFailAlloc_401_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; uint8_t v_tag_400_; 
v___x_399_ = lean_st_ref_put(v___y_358_, v___x_398_);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_393_, v_tag_400_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_406_; 
lean_dec_ref(v_a_365_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_371_, v_tag_406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v___y_407_, lean_object* v_ctx_x3f_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v_a_414_, lean_object* v_a_x3f_415_, lean_object* v___y_416_){
_start:
{
lean_object* v_res_417_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0(v___y_407_, v_ctx_x3f_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, v_a_414_, v_a_x3f_415_);
v_res_417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_417_, 0, _res.v0);
}
lean_dec(v_a_x3f_415_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_407_);
return v_res_417_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg(lean_object* v_x_418_, lean_object* v_ctx_x3f_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v___x_427_; lean_object* v_infoState_428_; uint8_t v_enabled_429_; 
v___x_427_ = lean_st_ref_get(v___y_425_);
v_infoState_428_ = lean_ctor_get(v___x_427_, 8);
lean_inc_ref(v_infoState_428_);
lean_dec(v___x_427_);
v_enabled_429_ = lean_ctor_get_uint8(v_infoState_428_, sizeof(void*)*3);
lean_dec_ref(v_infoState_428_);
if (v_enabled_429_ == 0)
{
lean_object* v___x_430_; 
lean_dec_ref(v_ctx_x3f_419_);
lean_inc(v___y_425_);
lean_inc_ref(v___y_424_);
lean_inc(v___y_423_);
lean_inc_ref(v___y_422_);
lean_inc(v___y_421_);
lean_inc_ref(v___y_420_);
v___x_430_ = lean_apply_7(v_x_418_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_430_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_430_);
lean_dec_ref(v___x_430_);
return _res;
}
else
{
lean_object* v___y_431_; uint8_t v___y_432_; lean_object* v_r_433_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg(v___y_425_);
v___y_431_ = _res.v0;
v___y_432_ = _res.v1;
}
lean_inc(v___y_425_);
lean_inc_ref(v___y_424_);
lean_inc(v___y_423_);
lean_inc_ref(v___y_422_);
lean_inc(v___y_421_);
lean_inc_ref(v___y_420_);
v_r_433_ = lean_apply_7(v_x_418_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, lean_box(0));
if (lean_ptr_tag(v_r_433_) == 0)
{
lean_object* v_a_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_445_; 
v_a_434_ = lean_ctor_get(v_r_433_, 0);
v_isSharedCheck_445_ = !lean_is_exclusive(v_r_433_);
if (v_isSharedCheck_445_ == 0)
{
v___x_436_ = v_r_433_;
v_isShared_437_ = v_isSharedCheck_445_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_a_434_);
lean_dec(v_r_433_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_445_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_439_; 
lean_inc(v_a_434_);
if (v_isShared_437_ == 0)
{
lean_ctor_set_tag(v___x_436_, 1);
v___x_439_ = v___x_436_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_a_434_);
v___x_439_ = v_reuseFailAlloc_444_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___y_440_; uint8_t v___y_441_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0(v___y_425_, v_ctx_x3f_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_431_, v___x_439_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
lean_dec_ref(v___x_439_);
if (v___y_441_ == 0)
{
uint8_t v_tag_442_; 
lean_dec(v___y_440_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v_a_434_, v_tag_442_};
return _res;
}
else
{
uint8_t v_tag_443_; 
lean_dec(v_a_434_);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_443_};
return _res;
}
}
}
}
else
{
lean_object* v_a_446_; lean_object* v___x_447_; lean_object* v___y_448_; uint8_t v___y_449_; 
v_a_446_ = lean_ctor_get(v_r_433_, 0);
lean_inc(v_a_446_);
lean_dec_ref_known(v_r_433_, 1);
v___x_447_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___lam__0(v___y_425_, v_ctx_x3f_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_431_, v___x_447_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
uint8_t v_tag_450_; 
lean_dec(v___y_448_);
v_tag_450_ = 1;
struct lean_results_1 _res = {v_a_446_, v_tag_450_};
return _res;
}
else
{
uint8_t v_tag_451_; 
lean_dec(v_a_446_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_451_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg___boxed(lean_object* v_x_452_, lean_object* v_ctx_x3f_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg(v_x_452_, v_ctx_x3f_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg(lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v___x_466_; lean_object* v_env_467_; lean_object* v___x_468_; lean_object* v_toCold_469_; lean_object* v_mctx_470_; lean_object* v_currNamespace_471_; lean_object* v_openDecls_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v_ngen_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v_tag_479_; 
v___x_466_ = lean_st_ref_get(v___y_464_);
v_env_467_ = lean_ctor_get(v___x_466_, 0);
lean_inc_ref(v_env_467_);
lean_dec(v___x_466_);
v___x_468_ = lean_st_ref_get(v___y_462_);
v_toCold_469_ = lean_ctor_get(v___y_463_, 0);
v_mctx_470_ = lean_ctor_get(v___x_468_, 0);
lean_inc_ref(v_mctx_470_);
lean_dec(v___x_468_);
v_currNamespace_471_ = lean_ctor_get(v_toCold_469_, 4);
v_openDecls_472_ = lean_ctor_get(v_toCold_469_, 5);
v___x_473_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_463_);
v___x_474_ = lean_st_ref_get(v___y_464_);
v_ngen_475_ = lean_ctor_get(v___x_474_, 2);
lean_inc_ref(v_ngen_475_);
lean_dec(v___x_474_);
v___x_476_ = lean_box(0);
v___x_477_ = l_Lean_instInhabitedFileMap_default;
lean_inc(v_openDecls_472_);
lean_inc(v_currNamespace_471_);
v___x_478_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_478_, 0, v_env_467_);
lean_ctor_set(v___x_478_, 1, v___x_476_);
lean_ctor_set(v___x_478_, 2, v___x_477_);
lean_ctor_set(v___x_478_, 3, v_mctx_470_);
lean_ctor_set(v___x_478_, 4, v___x_473_);
lean_ctor_set(v___x_478_, 5, v_currNamespace_471_);
lean_ctor_set(v___x_478_, 6, v_openDecls_472_);
lean_ctor_set(v___x_478_, 7, v_ngen_475_);
v_tag_479_ = 0;
struct lean_results_1 _res = {v___x_478_, v_tag_479_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_){
_start:
{
lean_object* v_res_484_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg(v___y_480_, v___y_481_, v___y_482_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2(lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
lean_object* v___y_492_; uint8_t v___y_493_; lean_object* v_toCold_494_; lean_object* v_fileMap_495_; lean_object* v_env_496_; lean_object* v_mctx_497_; lean_object* v_options_498_; lean_object* v_currNamespace_499_; lean_object* v_openDecls_500_; lean_object* v_ngen_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_510_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg(v___y_488_, v___y_489_, v___y_490_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
v_toCold_494_ = lean_ctor_get(v___y_489_, 0);
v_fileMap_495_ = lean_ctor_get(v_toCold_494_, 1);
v_env_496_ = lean_ctor_get(v___y_492_, 0);
v_mctx_497_ = lean_ctor_get(v___y_492_, 3);
v_options_498_ = lean_ctor_get(v___y_492_, 4);
v_currNamespace_499_ = lean_ctor_get(v___y_492_, 5);
v_openDecls_500_ = lean_ctor_get(v___y_492_, 6);
v_ngen_501_ = lean_ctor_get(v___y_492_, 7);
v_isSharedCheck_510_ = !lean_is_exclusive(v___y_492_);
if (v_isSharedCheck_510_ == 0)
{
lean_object* v_unused_511_; lean_object* v_unused_512_; 
v_unused_511_ = lean_ctor_get(v___y_492_, 2);
lean_dec(v_unused_511_);
v_unused_512_ = lean_ctor_get(v___y_492_, 1);
lean_dec(v_unused_512_);
v___x_503_ = v___y_492_;
v_isShared_504_ = v_isSharedCheck_510_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_ngen_501_);
lean_inc(v_openDecls_500_);
lean_inc(v_currNamespace_499_);
lean_inc(v_options_498_);
lean_inc(v_mctx_497_);
lean_inc(v_env_496_);
lean_dec(v___y_492_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_510_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_507_; 
v___x_505_ = lean_box(0);
lean_inc_ref(v_fileMap_495_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 2, v_fileMap_495_);
lean_ctor_set(v___x_503_, 1, v___x_505_);
v___x_507_ = v___x_503_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_env_496_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v___x_505_);
lean_ctor_set(v_reuseFailAlloc_509_, 2, v_fileMap_495_);
lean_ctor_set(v_reuseFailAlloc_509_, 3, v_mctx_497_);
lean_ctor_set(v_reuseFailAlloc_509_, 4, v_options_498_);
lean_ctor_set(v_reuseFailAlloc_509_, 5, v_currNamespace_499_);
lean_ctor_set(v_reuseFailAlloc_509_, 6, v_openDecls_500_);
lean_ctor_set(v_reuseFailAlloc_509_, 7, v_ngen_501_);
v___x_507_ = v_reuseFailAlloc_509_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
uint8_t v_tag_508_; 
v_tag_508_ = 0;
struct lean_results_1 _res = {v___x_507_, v_tag_508_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2___boxed(lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2(v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___lam__0(lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
lean_object* v___y_528_; uint8_t v___y_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v_tag_532_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2(v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
v___x_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_530_, 0, v___y_528_);
v___x_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
v_tag_532_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_532_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___lam__0___boxed(lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v_res_540_; 
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___lam__0(v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg(lean_object* v_x_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_){
_start:
{
lean_object* v___f_550_; 
v___f_550_ = ((lean_object*)(l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___closed__0));
return l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg(v_x_542_, v___f_550_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg___boxed(lean_object* v_x_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg(v_x_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0(lean_object* v_snd_562_, lean_object* v___x_563_, lean_object* v_____r_564_, lean_object* v_lctx_565_, lean_object* v_hs_566_, lean_object* v_info_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v_tag_580_; 
v___x_575_ = l_Lean_NameSet_insert(v_snd_562_, v___x_563_);
v___x_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_576_, 0, v_info_567_);
lean_ctor_set(v___x_576_, 1, v___x_575_);
v___x_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_577_, 0, v_hs_566_);
lean_ctor_set(v___x_577_, 1, v___x_576_);
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v_lctx_565_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
v___x_579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
v_tag_580_ = 0;
struct lean_results_1 _res = {v___x_579_, v_tag_580_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0___boxed(lean_object* v_snd_581_, lean_object* v___x_582_, lean_object* v_____r_583_, lean_object* v_lctx_584_, lean_object* v_hs_585_, lean_object* v_info_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v_res_594_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0(v_snd_581_, v___x_582_, v_____r_583_, v_lctx_584_, v_hs_585_, v_info_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v___y_592_);
lean_dec_ref(v___y_591_);
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1(lean_object* v_fst_595_, lean_object* v___f_596_, lean_object* v_snd_597_, lean_object* v_____r_598_, lean_object* v_lctx_599_, lean_object* v_info_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; uint8_t v___x_611_; 
v___x_608_ = lean_array_pop(v_fst_595_);
v___x_609_ = lean_array_get_size(v___x_608_);
v___x_610_ = lean_unsigned_to_nat(0u);
v___x_611_ = lean_nat_dec_eq(v___x_609_, v___x_610_);
if (v___x_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; 
lean_dec(v_snd_597_);
v___x_612_ = lean_box(0);
lean_inc(v___y_606_);
lean_inc_ref(v___y_605_);
lean_inc(v___y_604_);
lean_inc_ref(v___y_603_);
lean_inc(v___y_602_);
lean_inc_ref(v___y_601_);
v___x_613_ = lean_apply_11(v___f_596_, v___x_612_, v_lctx_599_, v___x_608_, v_info_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_613_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_613_);
lean_dec_ref(v___x_613_);
return _res;
}
else
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; uint8_t v_tag_618_; 
lean_dec_ref(v___f_596_);
v___x_614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_614_, 0, v_info_600_);
lean_ctor_set(v___x_614_, 1, v_snd_597_);
v___x_615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_608_);
lean_ctor_set(v___x_615_, 1, v___x_614_);
v___x_616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_616_, 0, v_lctx_599_);
lean_ctor_set(v___x_616_, 1, v___x_615_);
v___x_617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
v_tag_618_ = 0;
struct lean_results_1 _res = {v___x_617_, v_tag_618_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1___boxed(lean_object* v_fst_619_, lean_object* v___f_620_, lean_object* v_snd_621_, lean_object* v_____r_622_, lean_object* v_lctx_623_, lean_object* v_info_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_res_632_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1(v_fst_619_, v___f_620_, v_snd_621_, v_____r_622_, v_lctx_623_, v_info_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg(lean_object* v_upperBound_641_, lean_object* v___x_642_, lean_object* v_val_643_, lean_object* v_a_644_, lean_object* v_b_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_a_654_; lean_object* v___y_660_; uint8_t v___x_667_; 
v___x_667_ = lean_nat_dec_lt(v_a_644_, v_upperBound_641_);
if (v___x_667_ == 0)
{
uint8_t v_tag_668_; 
lean_dec(v_a_644_);
v_tag_668_ = 0;
struct lean_results_1 _res = {v_b_645_, v_tag_668_};
return _res;
}
else
{
lean_object* v_snd_669_; lean_object* v_snd_670_; lean_object* v_fst_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_742_; 
v_snd_669_ = lean_ctor_get(v_b_645_, 1);
lean_inc(v_snd_669_);
v_snd_670_ = lean_ctor_get(v_snd_669_, 1);
lean_inc(v_snd_670_);
v_fst_671_ = lean_ctor_get(v_b_645_, 0);
v_isSharedCheck_742_ = !lean_is_exclusive(v_b_645_);
if (v_isSharedCheck_742_ == 0)
{
lean_object* v_unused_743_; 
v_unused_743_ = lean_ctor_get(v_b_645_, 1);
lean_dec(v_unused_743_);
v___x_673_ = v_b_645_;
v_isShared_674_ = v_isSharedCheck_742_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_fst_671_);
lean_dec(v_b_645_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_742_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v_fst_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_740_; 
v_fst_675_ = lean_ctor_get(v_snd_669_, 0);
v_isSharedCheck_740_ = !lean_is_exclusive(v_snd_669_);
if (v_isSharedCheck_740_ == 0)
{
lean_object* v_unused_741_; 
v_unused_741_ = lean_ctor_get(v_snd_669_, 1);
lean_dec(v_unused_741_);
v___x_677_ = v_snd_669_;
v_isShared_678_ = v_isSharedCheck_740_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_fst_675_);
lean_dec(v_snd_669_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_740_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v_fst_679_; lean_object* v_snd_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_739_; 
v_fst_679_ = lean_ctor_get(v_snd_670_, 0);
v_snd_680_ = lean_ctor_get(v_snd_670_, 1);
v_isSharedCheck_739_ = !lean_is_exclusive(v_snd_670_);
if (v_isSharedCheck_739_ == 0)
{
v___x_682_ = v_snd_670_;
v_isShared_683_ = v_isSharedCheck_739_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_snd_680_);
lean_inc(v_fst_679_);
lean_dec(v_snd_670_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_739_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_684_ = lean_nat_sub(v___x_642_, v_a_644_);
v___x_685_ = lean_unsigned_to_nat(1u);
v___x_686_ = lean_nat_sub(v___x_684_, v___x_685_);
lean_dec(v___x_684_);
v___x_687_ = l_Lean_LocalContext_getAt_x3f(v_fst_671_, v___x_686_);
lean_dec(v___x_686_);
if (!lean_is_scalar(v___x_687_))
{
lean_object* v_val_697_; uint8_t v___x_698_; 
v_val_697_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_val_697_);
lean_dec_ref_known(v___x_687_, 1);
v___x_698_ = l_Lean_LocalDecl_isImplementationDetail(v_val_697_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; lean_object* v___f_700_; lean_object* v___x_725_; uint8_t v___x_726_; 
lean_del_object(v___x_677_);
lean_del_object(v___x_673_);
v___x_699_ = l_Lean_LocalDecl_userName(v_val_697_);
lean_inc_n(v___x_699_, 2);
lean_inc(v_snd_680_);
v___f_700_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0___boxed), 13, 2);
lean_closure_set(v___f_700_, 0, v_snd_680_);
lean_closure_set(v___f_700_, 1, v___x_699_);
v___x_725_ = l_Lean_extractMacroScopes(v___x_699_);
v___x_726_ = l_Lean_MacroScopesView_equalScope(v___x_725_, v_val_643_);
lean_dec_ref(v___x_725_);
if (v___x_726_ == 0)
{
lean_dec(v___x_699_);
goto v___jp_701_;
}
else
{
uint8_t v___x_727_; 
v___x_727_ = l_Lean_NameSet_contains(v_snd_680_, v___x_699_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; lean_object* v___x_729_; 
lean_dec_ref(v___f_700_);
lean_dec(v_val_697_);
lean_del_object(v___x_682_);
v___x_728_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__0(v_snd_680_, v___x_699_, v___x_728_, v_fst_671_, v_fst_675_, v_fst_679_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v___x_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_729_, 0, _res.v0);
}
v___y_660_ = v___x_729_;
goto v___jp_659_;
}
else
{
lean_dec(v___x_699_);
goto v___jp_701_;
}
}
v___jp_701_:
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_702_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2));
v___x_703_ = lean_box(0);
v___x_704_ = lean_array_get_size(v_fst_675_);
v___x_705_ = lean_nat_sub(v___x_704_, v___x_685_);
v___x_706_ = lean_array_get_borrowed(v___x_703_, v_fst_675_, v___x_705_);
lean_dec(v___x_705_);
lean_inc(v___x_706_);
v___x_707_ = l_Lean_Syntax_isOfKind(v___x_706_, v___x_702_);
if (v___x_707_ == 0)
{
lean_object* v___x_708_; lean_object* v___x_709_; 
lean_dec(v_val_697_);
lean_del_object(v___x_682_);
v___x_708_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1(v_fst_675_, v___f_700_, v_snd_680_, v___x_708_, v_fst_671_, v_fst_679_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v___x_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_709_, 0, _res.v0);
}
v___y_660_ = v___x_709_;
goto v___jp_659_;
}
else
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; uint8_t v___x_713_; 
v___x_710_ = lean_unsigned_to_nat(0u);
v___x_711_ = l_Lean_Syntax_getArg(v___x_706_, v___x_710_);
v___x_712_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__4));
lean_inc(v___x_711_);
v___x_713_ = l_Lean_Syntax_isOfKind(v___x_711_, v___x_712_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; lean_object* v___x_715_; 
lean_dec(v___x_711_);
lean_dec(v_val_697_);
lean_del_object(v___x_682_);
v___x_714_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1(v_fst_675_, v___f_700_, v_snd_680_, v___x_714_, v_fst_671_, v_fst_679_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v___x_715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_715_, 0, _res.v0);
}
v___y_660_ = v___x_715_;
goto v___jp_659_;
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_716_ = l_Lean_TSyntax_getId(v___x_711_);
v___x_717_ = l_Lean_LocalDecl_fvarId(v_val_697_);
lean_dec(v_val_697_);
v___x_718_ = l_Lean_LocalContext_setUserName(v_fst_671_, v___x_717_, v___x_716_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 1, v___x_711_);
lean_ctor_set(v___x_682_, 0, v___x_717_);
v___x_720_ = v___x_682_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v___x_711_);
v___x_720_ = v_reuseFailAlloc_724_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_721_ = lean_array_push(v_fst_679_, v___x_720_);
v___x_722_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___lam__1(v_fst_675_, v___f_700_, v_snd_680_, v___x_722_, v___x_718_, v___x_721_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v___x_723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_723_, 0, _res.v0);
}
v___y_660_ = v___x_723_;
goto v___jp_659_;
}
}
}
}
}
else
{
lean_object* v___x_731_; 
lean_dec(v_val_697_);
if (v_isShared_683_ == 0)
{
v___x_731_ = v___x_682_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_fst_679_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_snd_680_);
v___x_731_ = v_reuseFailAlloc_738_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v___x_733_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_731_);
v___x_733_ = v___x_677_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_fst_675_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v___x_731_);
v___x_733_ = v_reuseFailAlloc_737_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_735_; 
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 1, v___x_733_);
v___x_735_ = v___x_673_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_fst_671_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
v_a_654_ = v___x_735_;
goto v___jp_653_;
}
}
}
}
}
else
{
lean_object* v___x_689_; 
if (v_isShared_683_ == 0)
{
v___x_689_ = v___x_682_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_fst_679_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_snd_680_);
v___x_689_ = v_reuseFailAlloc_696_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
lean_object* v___x_691_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_689_);
v___x_691_ = v___x_677_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_fst_675_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v___x_689_);
v___x_691_ = v_reuseFailAlloc_695_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
lean_object* v___x_693_; 
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 1, v___x_691_);
v___x_693_ = v___x_673_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_fst_671_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v___x_691_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
v_a_654_ = v___x_693_;
goto v___jp_653_;
}
}
}
}
}
}
}
}
v___jp_653_:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = lean_unsigned_to_nat(1u);
v___x_656_ = lean_nat_add(v_a_644_, v___x_655_);
lean_dec(v_a_644_);
v_a_644_ = v___x_656_;
v_b_645_ = v_a_654_;
goto _start;
}
v___jp_659_:
{
if (lean_ptr_tag(v___y_660_) == 0)
{
lean_object* v_a_661_; 
v_a_661_ = lean_ctor_get(v___y_660_, 0);
lean_inc(v_a_661_);
lean_dec_ref_known(v___y_660_, 1);
if (lean_obj_tag(v_a_661_) == 0)
{
lean_object* v_a_662_; uint8_t v_tag_663_; 
lean_dec(v_a_644_);
v_a_662_ = lean_ctor_get(v_a_661_, 0);
lean_inc(v_a_662_);
lean_dec_ref_known(v_a_661_, 1);
v_tag_663_ = 0;
struct lean_results_1 _res = {v_a_662_, v_tag_663_};
return _res;
}
else
{
lean_object* v_a_664_; 
v_a_664_ = lean_ctor_get(v_a_661_, 0);
lean_inc(v_a_664_);
lean_dec_ref_known(v_a_661_, 1);
v_a_654_ = v_a_664_;
goto v___jp_653_;
}
}
else
{
lean_object* v_a_665_; uint8_t v_tag_666_; 
lean_dec(v_a_644_);
v_a_665_ = lean_ctor_get(v___y_660_, 0);
lean_inc(v_a_665_);
lean_dec_ref_known(v___y_660_, 1);
v_tag_666_ = 1;
struct lean_results_1 _res = {v_a_665_, v_tag_666_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___boxed(lean_object* v_upperBound_744_, lean_object* v___x_745_, lean_object* v_val_746_, lean_object* v_a_747_, lean_object* v_b_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg(v_upperBound_744_, v___x_745_, v_val_746_, v_a_747_, v_b_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec_ref(v_val_746_);
lean_dec(v___x_745_);
lean_dec(v_upperBound_744_);
return v_res_756_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0(uint8_t v_suppressElabErrors_765_, lean_object* v_x_766_){
_start:
{
if (lean_obj_tag(v_x_766_) == 1)
{
lean_object* v_pre_767_; 
v_pre_767_ = lean_ctor_get(v_x_766_, 0);
switch(lean_obj_tag(v_pre_767_))
{
case 1:
{
lean_object* v_pre_768_; 
v_pre_768_ = lean_ctor_get(v_pre_767_, 0);
switch(lean_obj_tag(v_pre_768_))
{
case 0:
{
lean_object* v_str_769_; lean_object* v_str_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v_str_769_ = lean_ctor_get(v_x_766_, 1);
v_str_770_ = lean_ctor_get(v_pre_767_, 1);
v___x_771_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__0));
v___x_772_ = lean_string_dec_eq(v_str_770_, v___x_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__1));
v___x_774_ = lean_string_dec_eq(v_str_770_, v___x_773_);
if (v___x_774_ == 0)
{
return v___x_774_;
}
else
{
lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_775_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__2));
v___x_776_ = lean_string_dec_eq(v_str_769_, v___x_775_);
if (v___x_776_ == 0)
{
return v___x_776_;
}
else
{
return v_suppressElabErrors_765_;
}
}
}
else
{
lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_777_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__3));
v___x_778_ = lean_string_dec_eq(v_str_769_, v___x_777_);
if (v___x_778_ == 0)
{
return v___x_778_;
}
else
{
return v_suppressElabErrors_765_;
}
}
}
case 1:
{
lean_object* v_pre_779_; 
v_pre_779_ = lean_ctor_get(v_pre_768_, 0);
if (lean_obj_tag(v_pre_779_) == 0)
{
lean_object* v_str_780_; lean_object* v_str_781_; lean_object* v_str_782_; lean_object* v___x_783_; uint8_t v___x_784_; 
v_str_780_ = lean_ctor_get(v_x_766_, 1);
v_str_781_ = lean_ctor_get(v_pre_767_, 1);
v_str_782_ = lean_ctor_get(v_pre_768_, 1);
v___x_783_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__4));
v___x_784_ = lean_string_dec_eq(v_str_782_, v___x_783_);
if (v___x_784_ == 0)
{
return v___x_784_;
}
else
{
lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_785_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__5));
v___x_786_ = lean_string_dec_eq(v_str_781_, v___x_785_);
if (v___x_786_ == 0)
{
return v___x_786_;
}
else
{
lean_object* v___x_787_; uint8_t v___x_788_; 
v___x_787_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__6));
v___x_788_ = lean_string_dec_eq(v_str_780_, v___x_787_);
if (v___x_788_ == 0)
{
return v___x_788_;
}
else
{
return v_suppressElabErrors_765_;
}
}
}
}
else
{
uint8_t v___x_789_; 
v___x_789_ = 0;
return v___x_789_;
}
}
default: 
{
uint8_t v___x_790_; 
v___x_790_ = 0;
return v___x_790_;
}
}
}
case 0:
{
lean_object* v_str_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v_str_791_ = lean_ctor_get(v_x_766_, 1);
v___x_792_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___closed__7));
v___x_793_ = lean_string_dec_eq(v_str_791_, v___x_792_);
if (v___x_793_ == 0)
{
return v___x_793_;
}
else
{
return v_suppressElabErrors_765_;
}
}
default: 
{
uint8_t v___x_794_; 
v___x_794_ = 0;
return v___x_794_;
}
}
}
else
{
uint8_t v___x_795_; 
v___x_795_ = 0;
return v___x_795_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_796_, lean_object* v_x_797_){
_start:
{
uint8_t v_suppressElabErrors_boxed_798_; uint8_t v_res_799_; lean_object* v_r_800_; 
v_suppressElabErrors_boxed_798_ = lean_unbox(v_suppressElabErrors_796_);
v_res_799_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0(v_suppressElabErrors_boxed_798_, v_x_797_);
lean_dec(v_x_797_);
v_r_800_ = lean_box(v_res_799_);
return v_r_800_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__20(lean_object* v_opts_801_, lean_object* v_opt_802_){
_start:
{
lean_object* v_name_803_; lean_object* v_defValue_804_; lean_object* v_map_805_; lean_object* v___x_806_; 
v_name_803_ = lean_ctor_get(v_opt_802_, 0);
v_defValue_804_ = lean_ctor_get(v_opt_802_, 1);
v_map_805_ = lean_ctor_get(v_opts_801_, 0);
v___x_806_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_805_, v_name_803_);
if (!lean_is_scalar(v___x_806_))
{
lean_object* v_val_808_; 
v_val_808_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_val_808_);
lean_dec_ref_known(v___x_806_, 1);
if (lean_obj_tag(v_val_808_) == 1)
{
uint8_t v_v_809_; 
v_v_809_ = lean_ctor_get_uint8(v_val_808_, 0);
lean_dec_ref_known(v_val_808_, 0);
return v_v_809_;
}
else
{
uint8_t v___x_810_; 
lean_dec(v_val_808_);
v___x_810_ = lean_unbox(v_defValue_804_);
return v___x_810_;
}
}
else
{
uint8_t v___x_807_; 
v___x_807_ = lean_unbox(v_defValue_804_);
return v___x_807_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__20___boxed(lean_object* v_opts_811_, lean_object* v_opt_812_){
_start:
{
uint8_t v_res_813_; lean_object* v_r_814_; 
v_res_813_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__20(v_opts_811_, v_opt_812_);
lean_dec_ref(v_opt_812_);
lean_dec_ref(v_opts_811_);
v_r_814_ = lean_box(v_res_813_);
return v_r_814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__19(lean_object* v_msgData_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___x_821_; lean_object* v_env_822_; uint8_t v___x_823_; lean_object* v_env_824_; lean_object* v___x_825_; lean_object* v_toCold_826_; lean_object* v_mctx_827_; lean_object* v_lctx_828_; lean_object* v_options_829_; lean_object* v___x_830_; lean_object* v___x_831_; uint8_t v_tag_832_; 
v___x_821_ = lean_st_ref_get(v___y_819_);
v_env_822_ = lean_ctor_get(v___x_821_, 0);
lean_inc_ref(v_env_822_);
lean_dec(v___x_821_);
v___x_823_ = 0;
v_env_824_ = l_Lean_Environment_setRecordingDeps(v_env_822_, v___x_823_);
v___x_825_ = lean_st_ref_get(v___y_817_);
v_toCold_826_ = lean_ctor_get(v___y_818_, 0);
v_mctx_827_ = lean_ctor_get(v___x_825_, 0);
lean_inc_ref(v_mctx_827_);
lean_dec(v___x_825_);
v_lctx_828_ = lean_ctor_get(v___y_816_, 2);
v_options_829_ = lean_ctor_get(v_toCold_826_, 2);
lean_inc_ref(v_options_829_);
lean_inc_ref(v_lctx_828_);
v___x_830_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_830_, 0, v_env_824_);
lean_ctor_set(v___x_830_, 1, v_mctx_827_);
lean_ctor_set(v___x_830_, 2, v_lctx_828_);
lean_ctor_set(v___x_830_, 3, v_options_829_);
v___x_831_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
lean_ctor_set(v___x_831_, 1, v_msgData_815_);
v_tag_832_ = 0;
struct lean_results_1 _res = {v___x_831_, v_tag_832_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__19___boxed(lean_object* v_msgData_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v_res_839_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__19(v_msgData_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v___y_837_);
lean_dec_ref(v___y_836_);
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
return v_res_839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg(lean_object* v_ref_841_, lean_object* v_msgData_842_, uint8_t v_severity_843_, uint8_t v_isSilent_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_){
_start:
{
uint8_t v___y_851_; lean_object* v___y_852_; uint8_t v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v_toCold_858_; lean_object* v___y_859_; lean_object* v___y_888_; lean_object* v___y_889_; uint8_t v___y_890_; uint8_t v___y_891_; uint8_t v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_909_; uint8_t v___y_910_; lean_object* v___y_911_; uint8_t v___y_912_; uint8_t v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; uint8_t v___y_919_; uint8_t v___y_920_; uint8_t v___x_930_; uint8_t v___y_932_; uint8_t v___x_938_; 
v___x_930_ = 2;
v___x_938_ = l_Lean_instBEqMessageSeverity_beq(v_severity_843_, v___x_930_);
if (v___x_938_ == 0)
{
v___y_932_ = v___x_938_;
goto v___jp_931_;
}
else
{
uint8_t v___x_939_; 
lean_inc_ref(v_msgData_842_);
v___x_939_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_842_);
if (v___x_939_ == 0)
{
v___y_932_ = v___x_939_;
goto v___jp_931_;
}
else
{
lean_object* v___x_940_; uint8_t v_tag_941_; 
lean_dec_ref(v_msgData_842_);
v___x_940_ = lean_box(0);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
}
v___jp_850_:
{
lean_object* v_currNamespace_860_; lean_object* v_openDecls_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v_env_866_; lean_object* v_nextMacroScope_867_; lean_object* v_ngen_868_; lean_object* v_auxDeclNGen_869_; lean_object* v_traceState_870_; lean_object* v_cache_871_; lean_object* v_recordedDeps_872_; lean_object* v_messages_873_; lean_object* v_infoState_874_; lean_object* v_snapshotTasks_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_886_; 
v_currNamespace_860_ = lean_ctor_get(v_toCold_858_, 4);
v_openDecls_861_ = lean_ctor_get(v_toCold_858_, 5);
lean_inc(v_openDecls_861_);
lean_inc(v_currNamespace_860_);
v___x_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_862_, 0, v_currNamespace_860_);
lean_ctor_set(v___x_862_, 1, v_openDecls_861_);
v___x_863_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
lean_ctor_set(v___x_863_, 1, v___y_856_);
lean_inc_ref(v___y_857_);
lean_inc_ref(v___y_854_);
v___x_864_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_864_, 0, v___y_854_);
lean_ctor_set(v___x_864_, 1, v___y_852_);
lean_ctor_set(v___x_864_, 2, v___y_855_);
lean_ctor_set(v___x_864_, 3, v___y_857_);
lean_ctor_set(v___x_864_, 4, v___x_863_);
lean_ctor_set_uint8(v___x_864_, sizeof(void*)*5, v___y_851_);
lean_ctor_set_uint8(v___x_864_, sizeof(void*)*5 + 1, v___y_853_);
lean_ctor_set_uint8(v___x_864_, sizeof(void*)*5 + 2, v_isSilent_844_);
v___x_865_ = lean_st_ref_take(v___y_859_);
v_env_866_ = lean_ctor_get(v___x_865_, 0);
v_nextMacroScope_867_ = lean_ctor_get(v___x_865_, 1);
v_ngen_868_ = lean_ctor_get(v___x_865_, 2);
v_auxDeclNGen_869_ = lean_ctor_get(v___x_865_, 3);
v_traceState_870_ = lean_ctor_get(v___x_865_, 4);
v_cache_871_ = lean_ctor_get(v___x_865_, 5);
v_recordedDeps_872_ = lean_ctor_get(v___x_865_, 6);
v_messages_873_ = lean_ctor_get(v___x_865_, 7);
v_infoState_874_ = lean_ctor_get(v___x_865_, 8);
v_snapshotTasks_875_ = lean_ctor_get(v___x_865_, 9);
v_isSharedCheck_886_ = !lean_is_exclusive(v___x_865_);
if (v_isSharedCheck_886_ == 0)
{
v___x_877_ = v___x_865_;
v_isShared_878_ = v_isSharedCheck_886_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_snapshotTasks_875_);
lean_inc(v_infoState_874_);
lean_inc(v_messages_873_);
lean_inc(v_recordedDeps_872_);
lean_inc(v_cache_871_);
lean_inc(v_traceState_870_);
lean_inc(v_auxDeclNGen_869_);
lean_inc(v_ngen_868_);
lean_inc(v_nextMacroScope_867_);
lean_inc(v_env_866_);
lean_dec(v___x_865_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_886_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_882_; 
v___x_879_ = lean_box(0);
v___x_880_ = l_Lean_MessageLog_add(v___x_864_, v_messages_873_);
if (v_isShared_878_ == 0)
{
lean_ctor_set(v___x_877_, 7, v___x_880_);
v___x_882_ = v___x_877_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_env_866_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_nextMacroScope_867_);
lean_ctor_set(v_reuseFailAlloc_885_, 2, v_ngen_868_);
lean_ctor_set(v_reuseFailAlloc_885_, 3, v_auxDeclNGen_869_);
lean_ctor_set(v_reuseFailAlloc_885_, 4, v_traceState_870_);
lean_ctor_set(v_reuseFailAlloc_885_, 5, v_cache_871_);
lean_ctor_set(v_reuseFailAlloc_885_, 6, v_recordedDeps_872_);
lean_ctor_set(v_reuseFailAlloc_885_, 7, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_885_, 8, v_infoState_874_);
lean_ctor_set(v_reuseFailAlloc_885_, 9, v_snapshotTasks_875_);
v___x_882_ = v_reuseFailAlloc_885_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
lean_object* v___x_883_; uint8_t v_tag_884_; 
v___x_883_ = lean_st_ref_put(v___y_859_, v___x_882_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_879_, v_tag_884_};
return _res;
}
}
}
v___jp_887_:
{
lean_object* v_fileName_896_; lean_object* v_fileMap_897_; lean_object* v___x_898_; lean_object* v___y_899_; uint8_t v___y_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
v_fileName_896_ = lean_ctor_get(v___y_894_, 0);
v_fileMap_897_ = lean_ctor_get(v___y_894_, 1);
v___x_898_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_842_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__19(v___x_898_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
v___y_899_ = _res.v0;
v___y_900_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_897_, 2);
v___x_901_ = l_Lean_FileMap_toPosition(v_fileMap_897_, v___y_893_);
lean_dec(v___y_893_);
v___x_902_ = l_Lean_FileMap_toPosition(v_fileMap_897_, v___y_895_);
lean_dec(v___y_895_);
v___x_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
v___x_904_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___closed__0));
if (v___y_892_ == 0)
{
lean_dec_ref(v___y_888_);
v___y_851_ = v___y_890_;
v___y_852_ = v___x_901_;
v___y_853_ = v___y_891_;
v___y_854_ = v_fileName_896_;
v___y_855_ = v___x_903_;
v___y_856_ = v___y_899_;
v___y_857_ = v___x_904_;
v_toCold_858_ = v___y_889_;
v___y_859_ = v___y_848_;
goto v___jp_850_;
}
else
{
uint8_t v___x_905_; 
lean_inc(v___y_899_);
v___x_905_ = l_Lean_MessageData_hasTag(v___y_888_, v___y_899_);
if (v___x_905_ == 0)
{
lean_object* v___x_906_; uint8_t v_tag_907_; 
lean_dec_ref_known(v___x_903_, 1);
lean_dec_ref(v___x_901_);
lean_dec(v___y_899_);
v___x_906_ = lean_box(0);
v_tag_907_ = 0;
struct lean_results_1 _res = {v___x_906_, v_tag_907_};
return _res;
}
else
{
v___y_851_ = v___y_890_;
v___y_852_ = v___x_901_;
v___y_853_ = v___y_891_;
v___y_854_ = v_fileName_896_;
v___y_855_ = v___x_903_;
v___y_856_ = v___y_899_;
v___y_857_ = v___x_904_;
v_toCold_858_ = v___y_889_;
v___y_859_ = v___y_848_;
goto v___jp_850_;
}
}
}
v___jp_908_:
{
lean_object* v___x_916_; 
v___x_916_ = l_Lean_Syntax_getTailPos_x3f(v___y_914_, v___y_912_);
lean_dec(v___y_914_);
if (!lean_is_scalar(v___x_916_))
{
lean_object* v_val_917_; 
v_val_917_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_val_917_);
lean_dec_ref_known(v___x_916_, 1);
v___y_888_ = v___y_909_;
v___y_889_ = v___y_911_;
v___y_890_ = v___y_912_;
v___y_891_ = v___y_913_;
v___y_892_ = v___y_910_;
v___y_893_ = v___y_915_;
v___y_894_ = v___y_911_;
v___y_895_ = v_val_917_;
goto v___jp_887_;
}
else
{
lean_inc(v___y_915_);
v___y_888_ = v___y_909_;
v___y_889_ = v___y_911_;
v___y_890_ = v___y_912_;
v___y_891_ = v___y_913_;
v___y_892_ = v___y_910_;
v___y_893_ = v___y_915_;
v___y_894_ = v___y_911_;
v___y_895_ = v___y_915_;
goto v___jp_887_;
}
}
v___jp_918_:
{
lean_object* v_toCold_921_; lean_object* v_ref_922_; uint8_t v_suppressElabErrors_923_; lean_object* v___x_924_; lean_object* v___f_925_; lean_object* v_ref_926_; lean_object* v___x_927_; 
v_toCold_921_ = lean_ctor_get(v___y_847_, 0);
v_ref_922_ = lean_ctor_get(v___y_847_, 2);
v_suppressElabErrors_923_ = lean_ctor_get_uint8(v___y_847_, sizeof(void*)*3 + 2);
v___x_924_ = lean_box(v_suppressElabErrors_923_);
v___f_925_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_925_, 0, v___x_924_);
v_ref_926_ = l_Lean_replaceRef(v_ref_841_, v_ref_922_);
v___x_927_ = l_Lean_Syntax_getPos_x3f(v_ref_926_, v___y_919_);
if (!lean_is_scalar(v___x_927_))
{
lean_object* v_val_929_; 
v_val_929_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_val_929_);
lean_dec_ref_known(v___x_927_, 1);
v___y_909_ = v___f_925_;
v___y_910_ = v_suppressElabErrors_923_;
v___y_911_ = v_toCold_921_;
v___y_912_ = v___y_919_;
v___y_913_ = v___y_920_;
v___y_914_ = v_ref_926_;
v___y_915_ = v_val_929_;
goto v___jp_908_;
}
else
{
lean_object* v___x_928_; 
v___x_928_ = lean_unsigned_to_nat(0u);
v___y_909_ = v___f_925_;
v___y_910_ = v_suppressElabErrors_923_;
v___y_911_ = v_toCold_921_;
v___y_912_ = v___y_919_;
v___y_913_ = v___y_920_;
v___y_914_ = v_ref_926_;
v___y_915_ = v___x_928_;
goto v___jp_908_;
}
}
v___jp_931_:
{
uint8_t v___x_933_; uint8_t v___x_934_; 
v___x_933_ = 1;
v___x_934_ = l_Lean_instBEqMessageSeverity_beq(v_severity_843_, v___x_933_);
if (v___x_934_ == 0)
{
v___y_919_ = v___y_932_;
v___y_920_ = v_severity_843_;
goto v___jp_918_;
}
else
{
lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_935_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_847_);
v___x_936_ = l_Lean_warningAsError;
v___x_937_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12_spec__20(v___x_935_, v___x_936_);
lean_dec_ref(v___x_935_);
if (v___x_937_ == 0)
{
v___y_919_ = v___y_932_;
v___y_920_ = v_severity_843_;
goto v___jp_918_;
}
else
{
v___y_919_ = v___y_932_;
v___y_920_ = v___x_930_;
goto v___jp_918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg___boxed(lean_object* v_ref_942_, lean_object* v_msgData_943_, lean_object* v_severity_944_, lean_object* v_isSilent_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
uint8_t v_severity_boxed_951_; uint8_t v_isSilent_boxed_952_; lean_object* v_res_953_; 
v_severity_boxed_951_ = lean_unbox(v_severity_944_);
v_isSilent_boxed_952_ = lean_unbox(v_isSilent_945_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg(v_ref_942_, v_msgData_943_, v_severity_boxed_951_, v_isSilent_boxed_952_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v_res_953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_953_, 0, _res.v0);
}
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v_ref_942_);
return v_res_953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7(lean_object* v_msgData_954_, uint8_t v_severity_955_, uint8_t v_isSilent_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_){
_start:
{
lean_object* v_ref_964_; 
v_ref_964_ = lean_ctor_get(v___y_961_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg(v_ref_964_, v_msgData_954_, v_severity_955_, v_isSilent_956_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7___boxed(lean_object* v_msgData_967_, lean_object* v_severity_968_, lean_object* v_isSilent_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
uint8_t v_severity_boxed_977_; uint8_t v_isSilent_boxed_978_; lean_object* v_res_979_; 
v_severity_boxed_977_ = lean_unbox(v_severity_968_);
v_isSilent_boxed_978_ = lean_unbox(v_isSilent_969_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7(v_msgData_967_, v_severity_boxed_977_, v_isSilent_boxed_978_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
v_res_979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_979_, 0, _res.v0);
}
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
return v_res_979_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4(lean_object* v_msgData_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
uint8_t v___x_988_; uint8_t v___x_989_; 
v___x_988_ = 2;
v___x_989_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7(v_msgData_980_, v___x_988_, v___x_989_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4___boxed(lean_object* v_msgData_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4(v_msgData_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
v_res_1000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1000_, 0, _res.v0);
}
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5(lean_object* v_as_1004_, size_t v_sz_1005_, size_t v_i_1006_, lean_object* v_b_1007_){
_start:
{
lean_object* v_a_1009_; uint8_t v___x_1013_; 
v___x_1013_ = lean_usize_dec_lt(v_i_1006_, v_sz_1005_);
if (v___x_1013_ == 0)
{
lean_inc_ref(v_b_1007_);
return v_b_1007_;
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v_a_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1014_ = lean_box(0);
v___x_1015_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___closed__0));
v_a_1016_ = lean_array_uget_borrowed(v_as_1004_, v_i_1006_);
v___x_1017_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__2));
lean_inc(v_a_1016_);
v___x_1018_ = l_Lean_Syntax_isOfKind(v_a_1016_, v___x_1017_);
if (v___x_1018_ == 0)
{
v_a_1009_ = v___x_1015_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = l_Lean_Syntax_getArg(v_a_1016_, v___x_1019_);
v___x_1021_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg___closed__4));
lean_inc(v___x_1020_);
v___x_1022_ = l_Lean_Syntax_isOfKind(v___x_1020_, v___x_1021_);
if (v___x_1022_ == 0)
{
lean_dec(v___x_1020_);
v_a_1009_ = v___x_1015_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1023_ = l_Lean_TSyntax_getId(v___x_1020_);
lean_dec(v___x_1020_);
v___x_1024_ = l_Lean_extractMacroScopes(v___x_1023_);
v___x_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
v___x_1026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
v___x_1027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
lean_ctor_set(v___x_1027_, 1, v___x_1014_);
return v___x_1027_;
}
}
}
v___jp_1008_:
{
size_t v___x_1010_; size_t v___x_1011_; 
v___x_1010_ = ((size_t)1ULL);
v___x_1011_ = lean_usize_add(v_i_1006_, v___x_1010_);
v_i_1006_ = v___x_1011_;
v_b_1007_ = v_a_1009_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___boxed(lean_object* v_as_1028_, lean_object* v_sz_1029_, lean_object* v_i_1030_, lean_object* v_b_1031_){
_start:
{
size_t v_sz_boxed_1032_; size_t v_i_boxed_1033_; lean_object* v_res_1034_; 
v_sz_boxed_1032_ = lean_unbox_usize(v_sz_1029_);
lean_dec(v_sz_1029_);
v_i_boxed_1033_ = lean_unbox_usize(v_i_1030_);
lean_dec(v_i_1030_);
v_res_1034_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5(v_as_1028_, v_sz_boxed_1032_, v_i_boxed_1033_, v_b_1031_);
lean_dec_ref(v_b_1031_);
lean_dec_ref(v_as_1028_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15_spec__18___redArg(lean_object* v_x_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
lean_object* v_ks_1039_; lean_object* v_vs_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1064_; 
v_ks_1039_ = lean_ctor_get(v_x_1035_, 0);
v_vs_1040_ = lean_ctor_get(v_x_1035_, 1);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_x_1035_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1042_ = v_x_1035_;
v_isShared_1043_ = v_isSharedCheck_1064_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_vs_1040_);
lean_inc(v_ks_1039_);
lean_dec(v_x_1035_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1064_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; uint8_t v___x_1045_; 
v___x_1044_ = lean_array_get_size(v_ks_1039_);
v___x_1045_ = lean_nat_dec_lt(v_x_1036_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1049_; 
lean_dec(v_x_1036_);
v___x_1046_ = lean_array_push(v_ks_1039_, v_x_1037_);
v___x_1047_ = lean_array_push(v_vs_1040_, v_x_1038_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 1, v___x_1047_);
lean_ctor_set(v___x_1042_, 0, v___x_1046_);
v___x_1049_ = v___x_1042_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
else
{
lean_object* v_k_x27_1051_; uint8_t v___x_1052_; 
v_k_x27_1051_ = lean_array_fget_borrowed(v_ks_1039_, v_x_1036_);
v___x_1052_ = l_Lean_instBEqMVarId_beq(v_x_1037_, v_k_x27_1051_);
if (v___x_1052_ == 0)
{
lean_object* v___x_1054_; 
if (v_isShared_1043_ == 0)
{
v___x_1054_ = v___x_1042_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_ks_1039_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v_vs_1040_);
v___x_1054_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = lean_unsigned_to_nat(1u);
v___x_1056_ = lean_nat_add(v_x_1036_, v___x_1055_);
lean_dec(v_x_1036_);
v_x_1035_ = v___x_1054_;
v_x_1036_ = v___x_1056_;
goto _start;
}
}
else
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1062_; 
v___x_1059_ = lean_array_fset(v_ks_1039_, v_x_1036_, v_x_1037_);
v___x_1060_ = lean_array_fset(v_vs_1040_, v_x_1036_, v_x_1038_);
lean_dec(v_x_1036_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 1, v___x_1060_);
lean_ctor_set(v___x_1042_, 0, v___x_1059_);
v___x_1062_ = v___x_1042_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v___x_1059_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v___x_1060_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15___redArg(lean_object* v_n_1065_, lean_object* v_k_1066_, lean_object* v_v_1067_){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = lean_unsigned_to_nat(0u);
v___x_1069_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15_spec__18___redArg(v_n_1065_, v___x_1068_, v_k_1066_, v_v_1067_);
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(lean_object* v_x_1071_, size_t v_x_1072_, size_t v_x_1073_, lean_object* v_x_1074_, lean_object* v_x_1075_){
_start:
{
if (lean_ptr_tag(v_x_1071_) == 0)
{
lean_object* v_es_1076_; size_t v___x_1077_; size_t v___x_1078_; lean_object* v_j_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
v_es_1076_ = lean_ctor_get(v_x_1071_, 0);
v___x_1077_ = ((size_t)31ULL);
v___x_1078_ = lean_usize_land(v_x_1072_, v___x_1077_);
v_j_1079_ = lean_usize_to_nat(v___x_1078_);
v___x_1080_ = lean_array_get_size(v_es_1076_);
v___x_1081_ = lean_nat_dec_lt(v_j_1079_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_dec(v_j_1079_);
lean_dec(v_x_1075_);
lean_dec(v_x_1074_);
return v_x_1071_;
}
else
{
lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1121_; 
lean_inc_ref(v_es_1076_);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_x_1071_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; 
v_unused_1122_ = lean_ctor_get(v_x_1071_, 0);
lean_dec(v_unused_1122_);
v___x_1083_ = v_x_1071_;
v_isShared_1084_ = v_isSharedCheck_1121_;
goto v_resetjp_1082_;
}
else
{
lean_dec(v_x_1071_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1121_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v_xs_1085_; lean_object* v_v_1086_; lean_object* v___x_1087_; lean_object* v_xs_x27_1088_; lean_object* v___y_1090_; 
v_xs_1085_ = lean_ensure_exclusive_array(v_es_1076_);
v_v_1086_ = lean_array_fget_borrowed(v_xs_1085_, v_j_1079_);
v___x_1087_ = lean_box(0);
v_xs_x27_1088_ = lean_array_fset_exclusive_no_dec(v_xs_1085_, v_j_1079_, v___x_1087_);
switch(lean_obj_tag(v_v_1086_))
{
case 0:
{
lean_object* v_key_1095_; lean_object* v_val_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1106_; 
v_key_1095_ = lean_ctor_get(v_v_1086_, 0);
v_val_1096_ = lean_ctor_get(v_v_1086_, 1);
v_isSharedCheck_1106_ = !lean_is_exclusive(v_v_1086_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1098_ = v_v_1086_;
v_isShared_1099_ = v_isSharedCheck_1106_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_val_1096_);
lean_inc(v_key_1095_);
lean_dec(v_v_1086_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1106_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
uint8_t v___x_1100_; 
v___x_1100_ = l_Lean_instBEqMVarId_beq(v_x_1074_, v_key_1095_);
if (v___x_1100_ == 0)
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
lean_del_object(v___x_1098_);
v___x_1101_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1095_, v_val_1096_, v_x_1074_, v_x_1075_);
v___x_1102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
v___y_1090_ = v___x_1102_;
goto v___jp_1089_;
}
else
{
lean_object* v___x_1104_; 
lean_dec(v_val_1096_);
lean_dec(v_key_1095_);
if (v_isShared_1099_ == 0)
{
lean_ctor_set(v___x_1098_, 1, v_x_1075_);
lean_ctor_set(v___x_1098_, 0, v_x_1074_);
v___x_1104_ = v___x_1098_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_x_1074_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_x_1075_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
v___y_1090_ = v___x_1104_;
goto v___jp_1089_;
}
}
}
}
case 1:
{
lean_object* v_node_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1119_; 
v_node_1107_ = lean_ctor_get(v_v_1086_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_v_1086_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1109_ = v_v_1086_;
v_isShared_1110_ = v_isSharedCheck_1119_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_node_1107_);
lean_dec(v_v_1086_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1119_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
size_t v___x_1111_; size_t v___x_1112_; size_t v___x_1113_; size_t v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1117_; 
v___x_1111_ = ((size_t)5ULL);
v___x_1112_ = lean_usize_shift_right(v_x_1072_, v___x_1111_);
v___x_1113_ = ((size_t)1ULL);
v___x_1114_ = lean_usize_add(v_x_1073_, v___x_1113_);
v___x_1115_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(v_node_1107_, v___x_1112_, v___x_1114_, v_x_1074_, v_x_1075_);
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 0, v___x_1115_);
v___x_1117_ = v___x_1109_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v___x_1115_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
v___y_1090_ = v___x_1117_;
goto v___jp_1089_;
}
}
}
case 2:
{
lean_object* v___x_1120_; 
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v_x_1074_);
lean_ctor_set(v___x_1120_, 1, v_x_1075_);
v___y_1090_ = v___x_1120_;
goto v___jp_1089_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1089_:
{
lean_object* v___x_1091_; lean_object* v___x_1093_; 
v___x_1091_ = lean_array_fset(v_xs_x27_1088_, v_j_1079_, v___y_1090_);
lean_dec(v_j_1079_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 0, v___x_1091_);
v___x_1093_ = v___x_1083_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v___x_1091_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
return v___x_1093_;
}
}
}
}
}
else
{
lean_object* v_ks_1123_; lean_object* v_vs_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1142_; 
v_ks_1123_ = lean_ctor_get(v_x_1071_, 0);
v_vs_1124_ = lean_ctor_get(v_x_1071_, 1);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_x_1071_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1126_ = v_x_1071_;
v_isShared_1127_ = v_isSharedCheck_1142_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_vs_1124_);
lean_inc(v_ks_1123_);
lean_dec(v_x_1071_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1142_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1129_; 
if (v_isShared_1127_ == 0)
{
v___x_1129_ = v___x_1126_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_ks_1123_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_vs_1124_);
v___x_1129_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v_newNode_1130_; size_t v___x_1131_; uint8_t v___x_1132_; 
v_newNode_1130_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15___redArg(v___x_1129_, v_x_1074_, v_x_1075_);
v___x_1131_ = ((size_t)7ULL);
v___x_1132_ = lean_usize_dec_le(v___x_1131_, v_x_1073_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v___x_1133_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1130_);
v___x_1134_ = lean_unsigned_to_nat(4u);
v___x_1135_ = lean_nat_dec_lt(v___x_1133_, v___x_1134_);
lean_dec(v___x_1133_);
if (v___x_1135_ == 0)
{
lean_object* v_ks_1136_; lean_object* v_vs_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v_ks_1136_ = lean_ctor_get(v_newNode_1130_, 0);
lean_inc_ref(v_ks_1136_);
v_vs_1137_ = lean_ctor_get(v_newNode_1130_, 1);
lean_inc_ref(v_vs_1137_);
lean_dec_ref(v_newNode_1130_);
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___closed__0);
v___x_1140_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg(v_x_1073_, v_ks_1136_, v_vs_1137_, v___x_1138_, v___x_1139_);
lean_dec_ref(v_vs_1137_);
lean_dec_ref(v_ks_1136_);
return v___x_1140_;
}
else
{
return v_newNode_1130_;
}
}
else
{
return v_newNode_1130_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg(size_t v_depth_1143_, lean_object* v_keys_1144_, lean_object* v_vals_1145_, lean_object* v_i_1146_, lean_object* v_entries_1147_){
_start:
{
lean_object* v___x_1148_; uint8_t v___x_1149_; 
v___x_1148_ = lean_array_get_size(v_keys_1144_);
v___x_1149_ = lean_nat_dec_lt(v_i_1146_, v___x_1148_);
if (v___x_1149_ == 0)
{
lean_dec(v_i_1146_);
return v_entries_1147_;
}
else
{
lean_object* v_k_1150_; lean_object* v_v_1151_; uint64_t v___x_1152_; size_t v_h_1153_; size_t v___x_1154_; lean_object* v___x_1155_; size_t v___x_1156_; size_t v___x_1157_; size_t v___x_1158_; size_t v_h_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v_k_1150_ = lean_array_fget_borrowed(v_keys_1144_, v_i_1146_);
v_v_1151_ = lean_array_fget_borrowed(v_vals_1145_, v_i_1146_);
v___x_1152_ = l_Lean_instHashableMVarId_hash(v_k_1150_);
v_h_1153_ = lean_uint64_to_usize(v___x_1152_);
v___x_1154_ = ((size_t)5ULL);
v___x_1155_ = lean_unsigned_to_nat(1u);
v___x_1156_ = ((size_t)1ULL);
v___x_1157_ = lean_usize_sub(v_depth_1143_, v___x_1156_);
v___x_1158_ = lean_usize_mul(v___x_1154_, v___x_1157_);
v_h_1159_ = lean_usize_shift_right(v_h_1153_, v___x_1158_);
v___x_1160_ = lean_nat_add(v_i_1146_, v___x_1155_);
lean_dec(v_i_1146_);
lean_inc(v_v_1151_);
lean_inc(v_k_1150_);
v___x_1161_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(v_entries_1147_, v_h_1159_, v_depth_1143_, v_k_1150_, v_v_1151_);
v_i_1146_ = v___x_1160_;
v_entries_1147_ = v___x_1161_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg___boxed(lean_object* v_depth_1163_, lean_object* v_keys_1164_, lean_object* v_vals_1165_, lean_object* v_i_1166_, lean_object* v_entries_1167_){
_start:
{
size_t v_depth_boxed_1168_; lean_object* v_res_1169_; 
v_depth_boxed_1168_ = lean_unbox_usize(v_depth_1163_);
lean_dec(v_depth_1163_);
v_res_1169_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg(v_depth_boxed_1168_, v_keys_1164_, v_vals_1165_, v_i_1166_, v_entries_1167_);
lean_dec_ref(v_vals_1165_);
lean_dec_ref(v_keys_1164_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_x_1170_, lean_object* v_x_1171_, lean_object* v_x_1172_, lean_object* v_x_1173_, lean_object* v_x_1174_){
_start:
{
size_t v_x_18595__boxed_1175_; size_t v_x_18596__boxed_1176_; lean_object* v_res_1177_; 
v_x_18595__boxed_1175_ = lean_unbox_usize(v_x_1171_);
lean_dec(v_x_1171_);
v_x_18596__boxed_1176_ = lean_unbox_usize(v_x_1172_);
lean_dec(v_x_1172_);
v_res_1177_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(v_x_1170_, v_x_18595__boxed_1175_, v_x_18596__boxed_1176_, v_x_1173_, v_x_1174_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5___redArg(lean_object* v_x_1178_, lean_object* v_x_1179_, lean_object* v_x_1180_){
_start:
{
uint64_t v___x_1181_; size_t v___x_1182_; size_t v___x_1183_; lean_object* v___x_1184_; 
v___x_1181_ = l_Lean_instHashableMVarId_hash(v_x_1179_);
v___x_1182_ = lean_uint64_to_usize(v___x_1181_);
v___x_1183_ = ((size_t)1ULL);
v___x_1184_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(v_x_1178_, v___x_1182_, v___x_1183_, v_x_1179_, v_x_1180_);
return v___x_1184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg(lean_object* v_mvarId_1185_, lean_object* v_val_1186_, lean_object* v___y_1187_){
_start:
{
lean_object* v___x_1189_; lean_object* v_mctx_1190_; lean_object* v_cache_1191_; lean_object* v_zetaDeltaFVarIds_1192_; lean_object* v_postponed_1193_; lean_object* v_diag_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1223_; 
v___x_1189_ = lean_st_ref_take(v___y_1187_);
v_mctx_1190_ = lean_ctor_get(v___x_1189_, 0);
v_cache_1191_ = lean_ctor_get(v___x_1189_, 1);
v_zetaDeltaFVarIds_1192_ = lean_ctor_get(v___x_1189_, 2);
v_postponed_1193_ = lean_ctor_get(v___x_1189_, 3);
v_diag_1194_ = lean_ctor_get(v___x_1189_, 4);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1196_ = v___x_1189_;
v_isShared_1197_ = v_isSharedCheck_1223_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_diag_1194_);
lean_inc(v_postponed_1193_);
lean_inc(v_zetaDeltaFVarIds_1192_);
lean_inc(v_cache_1191_);
lean_inc(v_mctx_1190_);
lean_dec(v___x_1189_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1223_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v_depth_1198_; lean_object* v_levelAssignDepth_1199_; lean_object* v_lmvarCounter_1200_; lean_object* v_mvarCounter_1201_; lean_object* v_lDecls_1202_; lean_object* v_decls_1203_; lean_object* v_userNames_1204_; lean_object* v_lAssignment_1205_; lean_object* v_eAssignment_1206_; lean_object* v_dAssignment_1207_; lean_object* v_instanceTypedMVars_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1222_; 
v_depth_1198_ = lean_ctor_get(v_mctx_1190_, 0);
v_levelAssignDepth_1199_ = lean_ctor_get(v_mctx_1190_, 1);
v_lmvarCounter_1200_ = lean_ctor_get(v_mctx_1190_, 2);
v_mvarCounter_1201_ = lean_ctor_get(v_mctx_1190_, 3);
v_lDecls_1202_ = lean_ctor_get(v_mctx_1190_, 4);
v_decls_1203_ = lean_ctor_get(v_mctx_1190_, 5);
v_userNames_1204_ = lean_ctor_get(v_mctx_1190_, 6);
v_lAssignment_1205_ = lean_ctor_get(v_mctx_1190_, 7);
v_eAssignment_1206_ = lean_ctor_get(v_mctx_1190_, 8);
v_dAssignment_1207_ = lean_ctor_get(v_mctx_1190_, 9);
v_instanceTypedMVars_1208_ = lean_ctor_get(v_mctx_1190_, 10);
v_isSharedCheck_1222_ = !lean_is_exclusive(v_mctx_1190_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1210_ = v_mctx_1190_;
v_isShared_1211_ = v_isSharedCheck_1222_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_instanceTypedMVars_1208_);
lean_inc(v_dAssignment_1207_);
lean_inc(v_eAssignment_1206_);
lean_inc(v_lAssignment_1205_);
lean_inc(v_userNames_1204_);
lean_inc(v_decls_1203_);
lean_inc(v_lDecls_1202_);
lean_inc(v_mvarCounter_1201_);
lean_inc(v_lmvarCounter_1200_);
lean_inc(v_levelAssignDepth_1199_);
lean_inc(v_depth_1198_);
lean_dec(v_mctx_1190_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1222_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1215_; 
v___x_1212_ = lean_box(0);
v___x_1213_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5___redArg(v_eAssignment_1206_, v_mvarId_1185_, v_val_1186_);
if (v_isShared_1211_ == 0)
{
lean_ctor_set(v___x_1210_, 8, v___x_1213_);
v___x_1215_ = v___x_1210_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v_depth_1198_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_levelAssignDepth_1199_);
lean_ctor_set(v_reuseFailAlloc_1221_, 2, v_lmvarCounter_1200_);
lean_ctor_set(v_reuseFailAlloc_1221_, 3, v_mvarCounter_1201_);
lean_ctor_set(v_reuseFailAlloc_1221_, 4, v_lDecls_1202_);
lean_ctor_set(v_reuseFailAlloc_1221_, 5, v_decls_1203_);
lean_ctor_set(v_reuseFailAlloc_1221_, 6, v_userNames_1204_);
lean_ctor_set(v_reuseFailAlloc_1221_, 7, v_lAssignment_1205_);
lean_ctor_set(v_reuseFailAlloc_1221_, 8, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1221_, 9, v_dAssignment_1207_);
lean_ctor_set(v_reuseFailAlloc_1221_, 10, v_instanceTypedMVars_1208_);
v___x_1215_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1217_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1215_);
v___x_1217_ = v___x_1196_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1215_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_cache_1191_);
lean_ctor_set(v_reuseFailAlloc_1220_, 2, v_zetaDeltaFVarIds_1192_);
lean_ctor_set(v_reuseFailAlloc_1220_, 3, v_postponed_1193_);
lean_ctor_set(v_reuseFailAlloc_1220_, 4, v_diag_1194_);
v___x_1217_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___x_1218_; uint8_t v_tag_1219_; 
v___x_1218_ = lean_st_ref_put(v___y_1187_, v___x_1217_);
v_tag_1219_ = 0;
struct lean_results_1 _res = {v___x_1212_, v_tag_1219_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg___boxed(lean_object* v_mvarId_1224_, lean_object* v_val_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
lean_object* v_res_1228_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg(v_mvarId_1224_, v_val_1225_, v___y_1226_);
v_res_1228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1228_, 0, _res.v0);
}
lean_dec(v___y_1226_);
return v_res_1228_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_renameInaccessibles___closed__1(void){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1231_ = l_Lean_NameSet_empty;
v___x_1232_ = ((lean_object*)(l_Lean_Elab_Tactic_renameInaccessibles___closed__0));
v___x_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
lean_ctor_set(v___x_1233_, 1, v___x_1231_);
return v___x_1233_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_renameInaccessibles___closed__3(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = ((lean_object*)(l_Lean_Elab_Tactic_renameInaccessibles___closed__2));
v___x_1236_ = l_Lean_stringToMessageData(v___x_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_renameInaccessibles(lean_object* v_mvarId_1239_, lean_object* v_hs_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1248_ = lean_array_get_size(v_hs_1240_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = lean_nat_dec_eq(v___x_1248_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___y_1251_; uint8_t v___y_1252_; 
lean_inc(v_mvarId_1239_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1239_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
v___y_1251_ = _res.v0;
v___y_1252_ = _res.v1;
}
if (v___y_1252_ == 0)
{
lean_object* v___x_1253_; lean_object* v___x_1254_; size_t v_sz_1255_; size_t v___x_1256_; lean_object* v___x_1257_; lean_object* v_fst_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1313_; 
v___x_1253_ = lean_box(0);
v___x_1254_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5___closed__0));
v_sz_1255_ = lean_array_size(v_hs_1240_);
v___x_1256_ = ((size_t)0ULL);
v___x_1257_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_renameInaccessibles_spec__5(v_hs_1240_, v_sz_1255_, v___x_1256_, v___x_1254_);
v_fst_1258_ = lean_ctor_get(v___x_1257_, 0);
v_isSharedCheck_1313_ = !lean_is_exclusive(v___x_1257_);
if (v_isSharedCheck_1313_ == 0)
{
lean_object* v_unused_1314_; 
v_unused_1314_ = lean_ctor_get(v___x_1257_, 1);
lean_dec(v_unused_1314_);
v___x_1260_ = v___x_1257_;
v_isShared_1261_ = v_isSharedCheck_1313_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_fst_1258_);
lean_dec(v___x_1257_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1313_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
if (!lean_is_scalar(v_fst_1258_))
{
lean_object* v_val_1263_; 
v_val_1263_ = lean_ctor_get(v_fst_1258_, 0);
lean_inc(v_val_1263_);
lean_dec_ref_known(v_fst_1258_, 1);
if (lean_obj_tag(v_val_1263_) == 1)
{
lean_object* v_val_1264_; lean_object* v_userName_1265_; lean_object* v_lctx_1266_; lean_object* v_type_1267_; lean_object* v_localInstances_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1272_; 
v_val_1264_ = lean_ctor_get(v_val_1263_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v_val_1263_, 1);
v_userName_1265_ = lean_ctor_get(v___y_1251_, 0);
lean_inc(v_userName_1265_);
v_lctx_1266_ = lean_ctor_get(v___y_1251_, 1);
lean_inc_ref(v_lctx_1266_);
v_type_1267_ = lean_ctor_get(v___y_1251_, 2);
lean_inc_ref(v_type_1267_);
v_localInstances_1268_ = lean_ctor_get(v___y_1251_, 4);
lean_inc_ref(v_localInstances_1268_);
lean_dec(v___y_1251_);
v___x_1269_ = lean_local_ctx_num_indices(v_lctx_1266_);
v___x_1270_ = lean_obj_once(&l_Lean_Elab_Tactic_renameInaccessibles___closed__1, &l_Lean_Elab_Tactic_renameInaccessibles___closed__1_once, _init_l_Lean_Elab_Tactic_renameInaccessibles___closed__1);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 1, v___x_1270_);
lean_ctor_set(v___x_1260_, 0, v_hs_1240_);
v___x_1272_ = v___x_1260_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v_hs_1240_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v___x_1270_);
v___x_1272_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; lean_object* v___y_1274_; uint8_t v___y_1275_; 
v___x_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1273_, 0, v_lctx_1266_);
lean_ctor_set(v___x_1273_, 1, v___x_1272_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg(v___x_1269_, v___x_1269_, v_val_1264_, v___x_1249_, v___x_1273_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
v___y_1274_ = _res.v0;
v___y_1275_ = _res.v1;
}
lean_dec(v_val_1264_);
lean_dec(v___x_1269_);
if (v___y_1275_ == 0)
{
lean_object* v_snd_1276_; lean_object* v_snd_1277_; lean_object* v_fst_1278_; lean_object* v_fst_1279_; lean_object* v_fst_1280_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v_snd_1276_ = lean_ctor_get(v___y_1274_, 1);
lean_inc(v_snd_1276_);
v_snd_1277_ = lean_ctor_get(v_snd_1276_, 1);
lean_inc(v_snd_1277_);
v_fst_1278_ = lean_ctor_get(v___y_1274_, 0);
lean_inc(v_fst_1278_);
lean_dec(v___y_1274_);
v_fst_1279_ = lean_ctor_get(v_snd_1276_, 0);
lean_inc(v_fst_1279_);
lean_dec(v_snd_1276_);
v_fst_1280_ = lean_ctor_get(v_snd_1277_, 0);
lean_inc(v_fst_1280_);
lean_dec(v_snd_1277_);
v___x_1304_ = lean_array_get_size(v_fst_1279_);
lean_dec(v_fst_1279_);
v___x_1305_ = lean_nat_dec_eq(v___x_1304_, v___x_1249_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; lean_object* v___y_1307_; uint8_t v___y_1308_; 
v___x_1306_ = lean_obj_once(&l_Lean_Elab_Tactic_renameInaccessibles___closed__3, &l_Lean_Elab_Tactic_renameInaccessibles___closed__3_once, _init_l_Lean_Elab_Tactic_renameInaccessibles___closed__3);
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4(v___x_1306_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
lean_dec(v___y_1307_);
v___y_1282_ = v_a_1241_;
v___y_1283_ = v_a_1242_;
v___y_1284_ = v_a_1243_;
v___y_1285_ = v_a_1244_;
v___y_1286_ = v_a_1245_;
v___y_1287_ = v_a_1246_;
goto v___jp_1281_;
}
else
{
uint8_t v_tag_1309_; 
lean_dec(v_fst_1280_);
lean_dec(v_fst_1278_);
lean_dec_ref(v_localInstances_1268_);
lean_dec_ref(v_type_1267_);
lean_dec(v_userName_1265_);
lean_dec(v_mvarId_1239_);
v_tag_1309_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1309_};
return _res;
}
}
else
{
v___y_1282_ = v_a_1241_;
v___y_1283_ = v_a_1242_;
v___y_1284_ = v_a_1243_;
v___y_1285_ = v_a_1244_;
v___y_1286_ = v_a_1245_;
v___y_1287_ = v_a_1246_;
goto v___jp_1281_;
}
v___jp_1281_:
{
uint8_t v___x_1288_; lean_object* v___y_1289_; uint8_t v___y_1290_; 
v___x_1288_ = 2;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v_fst_1278_, v_localInstances_1268_, v_type_1267_, v___x_1288_, v_userName_1265_, v___x_1249_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
v___y_1289_ = _res.v0;
v___y_1290_ = _res.v1;
}
if (v___y_1290_ == 0)
{
lean_object* v___x_1291_; size_t v_sz_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___f_1295_; lean_object* v___x_1296_; lean_object* v___y_1297_; uint8_t v___y_1298_; 
v___x_1291_ = l_Lean_Expr_mvarId_x21(v___y_1289_);
v_sz_1292_ = lean_array_size(v_fst_1280_);
v___x_1293_ = lean_box_usize(v_sz_1292_);
v___x_1294_ = ((lean_object*)(l_Lean_Elab_Tactic_renameInaccessibles___boxed__const__1));
v___f_1295_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_renameInaccessibles___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1295_, 0, v_fst_1280_);
lean_closure_set(v___f_1295_, 1, v___x_1293_);
lean_closure_set(v___f_1295_, 2, v___x_1294_);
lean_closure_set(v___f_1295_, 3, v___x_1253_);
lean_inc(v___x_1291_);
v___x_1296_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__1___boxed), 10, 3);
lean_closure_set(v___x_1296_, 0, lean_box(0));
lean_closure_set(v___x_1296_, 1, v___x_1291_);
lean_closure_set(v___x_1296_, 2, v___f_1295_);
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg(v___x_1296_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
if (v___y_1298_ == 0)
{
lean_object* v___y_1299_; uint8_t v___y_1300_; uint8_t v_tag_1301_; 
lean_dec(v___y_1297_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg(v_mvarId_1239_, v___y_1289_, v___y_1285_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
lean_dec(v___y_1299_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v___x_1291_, v_tag_1301_};
return _res;
}
else
{
uint8_t v_tag_1302_; 
lean_dec(v___x_1291_);
lean_dec(v___y_1289_);
lean_dec(v_mvarId_1239_);
v_tag_1302_ = 1;
struct lean_results_1 _res = {v___y_1297_, v_tag_1302_};
return _res;
}
}
else
{
uint8_t v_tag_1303_; 
lean_dec(v_fst_1280_);
lean_dec(v_mvarId_1239_);
v_tag_1303_ = 1;
struct lean_results_1 _res = {v___y_1289_, v_tag_1303_};
return _res;
}
}
}
else
{
uint8_t v_tag_1310_; 
lean_dec_ref(v_localInstances_1268_);
lean_dec_ref(v_type_1267_);
lean_dec(v_userName_1265_);
lean_dec(v_mvarId_1239_);
v_tag_1310_ = 1;
struct lean_results_1 _res = {v___y_1274_, v_tag_1310_};
return _res;
}
}
}
else
{
uint8_t v_tag_1312_; 
lean_dec(v_val_1263_);
lean_del_object(v___x_1260_);
lean_dec(v___y_1251_);
lean_dec_ref(v_hs_1240_);
v_tag_1312_ = 0;
struct lean_results_1 _res = {v_mvarId_1239_, v_tag_1312_};
return _res;
}
}
else
{
uint8_t v_tag_1262_; 
lean_del_object(v___x_1260_);
lean_dec(v___y_1251_);
lean_dec_ref(v_hs_1240_);
v_tag_1262_ = 0;
struct lean_results_1 _res = {v_mvarId_1239_, v_tag_1262_};
return _res;
}
}
}
else
{
uint8_t v_tag_1315_; 
lean_dec_ref(v_hs_1240_);
lean_dec(v_mvarId_1239_);
v_tag_1315_ = 1;
struct lean_results_1 _res = {v___y_1251_, v_tag_1315_};
return _res;
}
}
else
{
uint8_t v_tag_1316_; 
lean_dec_ref(v_hs_1240_);
v_tag_1316_ = 0;
struct lean_results_1 _res = {v_mvarId_1239_, v_tag_1316_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_renameInaccessibles___boxed(lean_object* v_mvarId_1317_, lean_object* v_hs_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v_res_1326_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_renameInaccessibles(v_mvarId_1317_, v_hs_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
v_res_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1326_, 0, _res.v0);
}
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
lean_dec(v_a_1322_);
lean_dec_ref(v_a_1321_);
lean_dec(v_a_1320_);
lean_dec_ref(v_a_1319_);
return v_res_1326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2(lean_object* v_00_u03b1_1327_, lean_object* v_x_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_){
_start:
{
return l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___redArg(v_x_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2___boxed(lean_object* v_00_u03b1_1338_, lean_object* v_x_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v_res_1347_; 
{
struct lean_results_1 _res = l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2(v_00_u03b1_1338_, v_x_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
v_res_1347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1347_, 0, _res.v0);
}
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
return v_res_1347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3(lean_object* v_mvarId_1348_, lean_object* v_val_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___redArg(v_mvarId_1348_, v_val_1349_, v___y_1353_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3___boxed(lean_object* v_mvarId_1359_, lean_object* v_val_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_res_1368_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3(v_mvarId_1359_, v_val_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
v_res_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1368_, 0, _res.v0);
}
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
return v_res_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6(lean_object* v_upperBound_1369_, lean_object* v___x_1370_, lean_object* v_val_1371_, lean_object* v_inst_1372_, lean_object* v_R_1373_, lean_object* v_a_1374_, lean_object* v_b_1375_, lean_object* v_c_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___redArg(v_upperBound_1369_, v___x_1370_, v_val_1371_, v_a_1374_, v_b_1375_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6___boxed(lean_object* v_upperBound_1386_, lean_object* v___x_1387_, lean_object* v_val_1388_, lean_object* v_inst_1389_, lean_object* v_R_1390_, lean_object* v_a_1391_, lean_object* v_b_1392_, lean_object* v_c_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v_res_1401_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_renameInaccessibles_spec__6(v_upperBound_1386_, v___x_1387_, v_val_1388_, v_inst_1389_, v_R_1390_, v_a_1391_, v_b_1392_, v_c_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
v_res_1401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1401_, 0, _res.v0);
}
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec_ref(v_val_1388_);
lean_dec(v___x_1387_);
lean_dec(v_upperBound_1386_);
return v_res_1401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3(lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
return l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___redArg(v___y_1405_, v___y_1406_, v___y_1407_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3___boxed(lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandContextInfo_saveNoFileMap___at___00Lean_Elab_CommandContextInfo_save___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__2_spec__3(v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5(lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___redArg(v___y_1424_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5___boxed(lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v_res_1435_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3_spec__5(v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_);
v_res_1435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1435_, 0, _res.v0);
}
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
return v_res_1435_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3(lean_object* v_00_u03b1_1436_, lean_object* v_x_1437_, lean_object* v_ctx_x3f_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
return l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___redArg(v_x_1437_, v_ctx_x3f_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1448_, lean_object* v_x_1449_, lean_object* v_ctx_x3f_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_){
_start:
{
lean_object* v_res_1458_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___at___00Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_renameInaccessibles_spec__2_spec__3(v_00_u03b1_1448_, v_x_1449_, v_ctx_x3f_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_);
v_res_1458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1458_, 0, _res.v0);
}
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
lean_dec(v___y_1454_);
lean_dec_ref(v___y_1453_);
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5(lean_object* v_00_u03b2_1459_, lean_object* v_x_1460_, lean_object* v_x_1461_, lean_object* v_x_1462_){
_start:
{
lean_object* v___x_1463_; 
v___x_1463_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5___redArg(v_x_1460_, v_x_1461_, v_x_1462_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_1464_, lean_object* v_x_1465_, size_t v_x_1466_, size_t v_x_1467_, lean_object* v_x_1468_, lean_object* v_x_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___redArg(v_x_1465_, v_x_1466_, v_x_1467_, v_x_1468_, v_x_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1471_, lean_object* v_x_1472_, lean_object* v_x_1473_, lean_object* v_x_1474_, lean_object* v_x_1475_, lean_object* v_x_1476_){
_start:
{
size_t v_x_19159__boxed_1477_; size_t v_x_19160__boxed_1478_; lean_object* v_res_1479_; 
v_x_19159__boxed_1477_ = lean_unbox_usize(v_x_1473_);
lean_dec(v_x_1473_);
v_x_19160__boxed_1478_ = lean_unbox_usize(v_x_1474_);
lean_dec(v_x_1474_);
v_res_1479_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9(v_00_u03b2_1471_, v_x_1472_, v_x_19159__boxed_1477_, v_x_19160__boxed_1478_, v_x_1475_, v_x_1476_);
return v_res_1479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12(lean_object* v_ref_1480_, lean_object* v_msgData_1481_, uint8_t v_severity_1482_, uint8_t v_isSilent_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___redArg(v_ref_1480_, v_msgData_1481_, v_severity_1482_, v_isSilent_1483_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12___boxed(lean_object* v_ref_1493_, lean_object* v_msgData_1494_, lean_object* v_severity_1495_, lean_object* v_isSilent_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
uint8_t v_severity_boxed_1504_; uint8_t v_isSilent_boxed_1505_; lean_object* v_res_1506_; 
v_severity_boxed_1504_ = lean_unbox(v_severity_1495_);
v_isSilent_boxed_1505_ = lean_unbox(v_isSilent_1496_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_renameInaccessibles_spec__4_spec__7_spec__12(v_ref_1493_, v_msgData_1494_, v_severity_boxed_1504_, v_isSilent_boxed_1505_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_);
v_res_1506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1506_, 0, _res.v0);
}
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v_ref_1493_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15(lean_object* v_00_u03b2_1507_, lean_object* v_n_1508_, lean_object* v_k_1509_, lean_object* v_v_1510_){
_start:
{
lean_object* v___x_1511_; 
v___x_1511_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15___redArg(v_n_1508_, v_k_1509_, v_v_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16(lean_object* v_00_u03b2_1512_, size_t v_depth_1513_, lean_object* v_keys_1514_, lean_object* v_vals_1515_, lean_object* v_heq_1516_, lean_object* v_i_1517_, lean_object* v_entries_1518_){
_start:
{
lean_object* v___x_1519_; 
v___x_1519_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___redArg(v_depth_1513_, v_keys_1514_, v_vals_1515_, v_i_1517_, v_entries_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16___boxed(lean_object* v_00_u03b2_1520_, lean_object* v_depth_1521_, lean_object* v_keys_1522_, lean_object* v_vals_1523_, lean_object* v_heq_1524_, lean_object* v_i_1525_, lean_object* v_entries_1526_){
_start:
{
size_t v_depth_boxed_1527_; lean_object* v_res_1528_; 
v_depth_boxed_1527_ = lean_unbox_usize(v_depth_1521_);
lean_dec(v_depth_1521_);
v_res_1528_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__16(v_00_u03b2_1520_, v_depth_boxed_1527_, v_keys_1522_, v_vals_1523_, v_heq_1524_, v_i_1525_, v_entries_1526_);
lean_dec_ref(v_vals_1523_);
lean_dec_ref(v_keys_1522_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15_spec__18(lean_object* v_00_u03b2_1529_, lean_object* v_x_1530_, lean_object* v_x_1531_, lean_object* v_x_1532_, lean_object* v_x_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_renameInaccessibles_spec__3_spec__5_spec__9_spec__15_spec__18___redArg(v_x_1530_, v_x_1531_, v_x_1532_, v_x_1533_);
return v___x_1534_;
}
}
lean_object* runtime_initialize_Lean_Elab_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Binders(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_RenameInaccessibles(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Binders(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_RenameInaccessibles(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Term(uint8_t builtin);
lean_object* initialize_Lean_Elab_Binders(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_RenameInaccessibles(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Binders(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_RenameInaccessibles(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_RenameInaccessibles(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_RenameInaccessibles(builtin);
}
#ifdef __cplusplus
}
#endif
