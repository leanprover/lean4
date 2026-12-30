// Lean compiler output
// Module: Lean.Elab.Tactic.VCGen.Driver
// Imports: public import Lean.Elab.Tactic.Meta public import Lean.Elab.Tactic.VCGen.Context public import Lean.Elab.Tactic.VCGen.Solve public import Lean.Meta.Sym.Grind import Lean.Elab.Tactic.RenameInaccessibles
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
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
uint8_t l_Lean_Elab_isAbortExceptionId(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_setTag___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_Tactic_Do_SpecAttr_isSpecInvariantType(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_renameInaccessibles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
struct lean_results_1 l_Lean_MVarId_setKind___redArg(lean_object*, uint8_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_cleanupVC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEqFast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_finalizeJoinPoint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_VCGen_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception: "};
static const lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0 = (const lean_object*)&l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "invariantDotAlt"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(174, 218, 225, 197, 89, 244, 133, 64)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "invariantCaseAlt"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__4_value),LEAN_SCALAR_PTR_LITERAL(163, 146, 32, 128, 83, 151, 179, 6)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "caseArg"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__6_value),LEAN_SCALAR_PTR_LITERAL(151, 119, 254, 229, 232, 21, 225, 201)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cdotTk"};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__8_value),LEAN_SCALAR_PTR_LITERAL(117, 126, 44, 217, 38, 3, 69, 145)}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9_value;
static const lean_array_object l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___boxed(lean_object**);
static const lean_closure_object l_Lean_Elab_Tactic_VCGen_emitVC___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simp___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_VCGen_emitVC___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_emitVC___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_emitVC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_emitVC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_work(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_work___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "vc"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_run___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_run___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_run___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_run___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_run___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_run___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_run___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_run___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_VCGen_run___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_VCGen_run___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(v_e_30_, v___y_34_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___boxed(lean_object* v_e_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2(v_e_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v___y_46_);
lean_dec_ref(v___y_45_);
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0(lean_object* v_x_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v___x_57_; 
lean_inc(v___y_51_);
lean_inc_ref(v___y_50_);
v___x_57_ = lean_apply_7(v_x_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_57_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_57_);
lean_dec_ref(v___x_57_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0___boxed(lean_object* v_x_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0(v_x_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(lean_object* v_mvarId_67_, lean_object* v_x_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v___f_76_; lean_object* v___y_77_; uint8_t v___y_78_; 
lean_inc(v___y_70_);
lean_inc_ref(v___y_69_);
v___f_76_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_76_, 0, v_x_68_);
lean_closure_set(v___f_76_, 1, v___y_69_);
lean_closure_set(v___f_76_, 2, v___y_70_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_67_, v___f_76_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
struct lean_results_1 _res = {v___y_77_, v___y_78_};
return _res;
}
else
{
uint8_t v_tag_79_; 
v_tag_79_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_79_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___boxed(lean_object* v_mvarId_80_, lean_object* v_x_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(v_mvarId_80_, v_x_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
return v_res_89_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4(lean_object* v_00_u03b1_90_, lean_object* v_mvarId_91_, lean_object* v_x_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(v_mvarId_91_, v_x_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___boxed(lean_object* v_00_u03b1_102_, lean_object* v_mvarId_103_, lean_object* v_x_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4(v_00_u03b1_102_, v_mvarId_103_, v_x_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0(lean_object* v___x_113_, uint8_t v___x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_113_, v___x_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0___boxed(lean_object* v___x_124_, lean_object* v___x_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
uint8_t v___x_17623__boxed_133_; lean_object* v_res_134_; 
v___x_17623__boxed_133_ = lean_unbox(v___x_125_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0(v___x_124_, v___x_17623__boxed_133_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1(lean_object* v___x_135_, lean_object* v_mv_136_, lean_object* v_fst_137_, lean_object* v_snd_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
lean_object* v_toCold_146_; lean_object* v_currRecDepth_147_; lean_object* v_ref_148_; uint16_t v_optionFlags_149_; uint8_t v_suppressElabErrors_150_; uint8_t v_checkDeprecated_151_; uint8_t v_isRecordingDeps_152_; lean_object* v_ref_153_; lean_object* v___x_154_; lean_object* v___y_155_; uint8_t v___y_156_; 
v_toCold_146_ = lean_ctor_get(v___y_143_, 0);
v_currRecDepth_147_ = lean_ctor_get(v___y_143_, 1);
v_ref_148_ = lean_ctor_get(v___y_143_, 2);
v_optionFlags_149_ = lean_ctor_get_uint16(v___y_143_, sizeof(void*)*3);
v_suppressElabErrors_150_ = lean_ctor_get_uint8(v___y_143_, sizeof(void*)*3 + 2);
v_checkDeprecated_151_ = lean_ctor_get_uint8(v___y_143_, sizeof(void*)*3 + 3);
v_isRecordingDeps_152_ = lean_ctor_get_uint8(v___y_143_, sizeof(void*)*3 + 4);
v_ref_153_ = l_Lean_replaceRef(v___x_135_, v_ref_148_);
lean_inc(v_currRecDepth_147_);
lean_inc_ref(v_toCold_146_);
v___x_154_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_154_, 0, v_toCold_146_);
lean_ctor_set(v___x_154_, 1, v_currRecDepth_147_);
lean_ctor_set(v___x_154_, 2, v_ref_153_);
lean_ctor_set_uint16(v___x_154_, sizeof(void*)*3, v_optionFlags_149_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*3 + 2, v_suppressElabErrors_150_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*3 + 3, v_checkDeprecated_151_);
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*3 + 4, v_isRecordingDeps_152_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_renameInaccessibles(v_mv_136_, v_fst_137_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___x_154_, v___y_144_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
lean_dec_ref_known(v___x_154_, 3);
if (v___y_156_ == 0)
{
lean_object* v___y_157_; uint8_t v___y_158_; 
lean_inc(v___y_155_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_155_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
lean_object* v___x_159_; uint8_t v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; lean_object* v___x_166_; lean_object* v___f_167_; 
v___x_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_159_, 0, v___y_157_);
v___x_160_ = 1;
v___x_161_ = lean_box(0);
v___x_162_ = lean_box(v___x_160_);
v___x_163_ = lean_box(v___x_160_);
v___x_164_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_164_, 0, v_snd_138_);
lean_closure_set(v___x_164_, 1, v___x_159_);
lean_closure_set(v___x_164_, 2, v___x_162_);
lean_closure_set(v___x_164_, 3, v___x_163_);
lean_closure_set(v___x_164_, 4, v___x_161_);
v___x_165_ = 1;
v___x_166_ = lean_box(v___x_165_);
v___f_167_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0___boxed), 9, 2);
lean_closure_set(v___f_167_, 0, v___x_164_);
lean_closure_set(v___f_167_, 1, v___x_166_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(v___y_155_, v___f_167_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
}
else
{
lean_dec(v___y_155_);
lean_dec(v_snd_138_);
struct lean_results_1 _res = {v___y_157_, v___y_158_};
return _res;
}
}
else
{
uint8_t v_tag_170_; 
lean_dec(v_snd_138_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_155_, v_tag_170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1___boxed(lean_object* v___x_171_, lean_object* v_mv_172_, lean_object* v_fst_173_, lean_object* v_snd_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1(v___x_171_, v_mv_172_, v_fst_173_, v_snd_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___x_171_);
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(lean_object* v_elabRhs_183_, lean_object* v_termCtx_184_, lean_object* v___x_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___y_193_; uint8_t v___y_194_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v_elabRhs_183_, v_termCtx_184_, v___x_185_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
lean_object* v_fst_195_; uint8_t v_tag_196_; 
v_fst_195_ = lean_ctor_get(v___y_193_, 0);
lean_inc(v_fst_195_);
lean_dec(v___y_193_);
v_tag_196_ = 0;
struct lean_results_1 _res = {v_fst_195_, v_tag_196_};
return _res;
}
else
{
uint8_t v_tag_197_; 
v_tag_197_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_197_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2___boxed(lean_object* v_elabRhs_198_, lean_object* v_termCtx_199_, lean_object* v___x_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(v_elabRhs_198_, v_termCtx_199_, v___x_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(lean_object* v_x_209_, lean_object* v_x_210_, lean_object* v_x_211_, lean_object* v_x_212_){
_start:
{
lean_object* v_ks_213_; lean_object* v_vs_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_238_; 
v_ks_213_ = lean_ctor_get(v_x_209_, 0);
v_vs_214_ = lean_ctor_get(v_x_209_, 1);
v_isSharedCheck_238_ = !lean_is_exclusive(v_x_209_);
if (v_isSharedCheck_238_ == 0)
{
v___x_216_ = v_x_209_;
v_isShared_217_ = v_isSharedCheck_238_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_vs_214_);
lean_inc(v_ks_213_);
lean_dec(v_x_209_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_238_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_218_ = lean_array_get_size(v_ks_213_);
v___x_219_ = lean_nat_dec_lt(v_x_210_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_223_; 
lean_dec(v_x_210_);
v___x_220_ = lean_array_push(v_ks_213_, v_x_211_);
v___x_221_ = lean_array_push(v_vs_214_, v_x_212_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v___x_221_);
lean_ctor_set(v___x_216_, 0, v___x_220_);
v___x_223_ = v___x_216_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v___x_221_);
v___x_223_ = v_reuseFailAlloc_224_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
return v___x_223_;
}
}
else
{
lean_object* v_k_x27_225_; uint8_t v___x_226_; 
v_k_x27_225_ = lean_array_fget_borrowed(v_ks_213_, v_x_210_);
v___x_226_ = l_Lean_instBEqMVarId_beq(v_x_211_, v_k_x27_225_);
if (v___x_226_ == 0)
{
lean_object* v___x_228_; 
if (v_isShared_217_ == 0)
{
v___x_228_ = v___x_216_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_ks_213_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_vs_214_);
v___x_228_ = v_reuseFailAlloc_232_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = lean_unsigned_to_nat(1u);
v___x_230_ = lean_nat_add(v_x_210_, v___x_229_);
lean_dec(v_x_210_);
v_x_209_ = v___x_228_;
v_x_210_ = v___x_230_;
goto _start;
}
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_233_ = lean_array_fset(v_ks_213_, v_x_210_, v_x_211_);
v___x_234_ = lean_array_fset(v_vs_214_, v_x_210_, v_x_212_);
lean_dec(v_x_210_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v___x_234_);
lean_ctor_set(v___x_216_, 0, v___x_233_);
v___x_236_ = v___x_216_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v___x_234_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(lean_object* v_n_239_, lean_object* v_k_240_, lean_object* v_v_241_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_unsigned_to_nat(0u);
v___x_243_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(v_n_239_, v___x_242_, v_k_240_, v_v_241_);
return v___x_243_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(lean_object* v_x_245_, size_t v_x_246_, size_t v_x_247_, lean_object* v_x_248_, lean_object* v_x_249_){
_start:
{
if (lean_ptr_tag(v_x_245_) == 0)
{
lean_object* v_es_250_; size_t v___x_251_; size_t v___x_252_; lean_object* v_j_253_; lean_object* v___x_254_; uint8_t v___x_255_; 
v_es_250_ = lean_ctor_get(v_x_245_, 0);
v___x_251_ = ((size_t)31ULL);
v___x_252_ = lean_usize_land(v_x_246_, v___x_251_);
v_j_253_ = lean_usize_to_nat(v___x_252_);
v___x_254_ = lean_array_get_size(v_es_250_);
v___x_255_ = lean_nat_dec_lt(v_j_253_, v___x_254_);
if (v___x_255_ == 0)
{
lean_dec(v_j_253_);
lean_dec(v_x_249_);
lean_dec(v_x_248_);
return v_x_245_;
}
else
{
lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_295_; 
lean_inc_ref(v_es_250_);
v_isSharedCheck_295_ = !lean_is_exclusive(v_x_245_);
if (v_isSharedCheck_295_ == 0)
{
lean_object* v_unused_296_; 
v_unused_296_ = lean_ctor_get(v_x_245_, 0);
lean_dec(v_unused_296_);
v___x_257_ = v_x_245_;
v_isShared_258_ = v_isSharedCheck_295_;
goto v_resetjp_256_;
}
else
{
lean_dec(v_x_245_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_295_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v_xs_259_; lean_object* v_v_260_; lean_object* v___x_261_; lean_object* v_xs_x27_262_; lean_object* v___y_264_; 
v_xs_259_ = lean_ensure_exclusive_array(v_es_250_);
v_v_260_ = lean_array_fget_borrowed(v_xs_259_, v_j_253_);
v___x_261_ = lean_box(0);
v_xs_x27_262_ = lean_array_fset_exclusive_no_dec(v_xs_259_, v_j_253_, v___x_261_);
switch(lean_obj_tag(v_v_260_))
{
case 0:
{
lean_object* v_key_269_; lean_object* v_val_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_280_; 
v_key_269_ = lean_ctor_get(v_v_260_, 0);
v_val_270_ = lean_ctor_get(v_v_260_, 1);
v_isSharedCheck_280_ = !lean_is_exclusive(v_v_260_);
if (v_isSharedCheck_280_ == 0)
{
v___x_272_ = v_v_260_;
v_isShared_273_ = v_isSharedCheck_280_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_val_270_);
lean_inc(v_key_269_);
lean_dec(v_v_260_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_280_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
uint8_t v___x_274_; 
v___x_274_ = l_Lean_instBEqMVarId_beq(v_x_248_, v_key_269_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; lean_object* v___x_276_; 
lean_del_object(v___x_272_);
v___x_275_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_269_, v_val_270_, v_x_248_, v_x_249_);
v___x_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
v___y_264_ = v___x_276_;
goto v___jp_263_;
}
else
{
lean_object* v___x_278_; 
lean_dec(v_val_270_);
lean_dec(v_key_269_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 1, v_x_249_);
lean_ctor_set(v___x_272_, 0, v_x_248_);
v___x_278_ = v___x_272_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v_x_248_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_x_249_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
v___y_264_ = v___x_278_;
goto v___jp_263_;
}
}
}
}
case 1:
{
lean_object* v_node_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_293_; 
v_node_281_ = lean_ctor_get(v_v_260_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v_v_260_);
if (v_isSharedCheck_293_ == 0)
{
v___x_283_ = v_v_260_;
v_isShared_284_ = v_isSharedCheck_293_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_node_281_);
lean_dec(v_v_260_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_293_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
size_t v___x_285_; size_t v___x_286_; size_t v___x_287_; size_t v___x_288_; lean_object* v___x_289_; lean_object* v___x_291_; 
v___x_285_ = ((size_t)5ULL);
v___x_286_ = lean_usize_shift_right(v_x_246_, v___x_285_);
v___x_287_ = ((size_t)1ULL);
v___x_288_ = lean_usize_add(v_x_247_, v___x_287_);
v___x_289_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_node_281_, v___x_286_, v___x_288_, v_x_248_, v_x_249_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 0, v___x_289_);
v___x_291_ = v___x_283_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
v___y_264_ = v___x_291_;
goto v___jp_263_;
}
}
}
case 2:
{
lean_object* v___x_294_; 
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v_x_248_);
lean_ctor_set(v___x_294_, 1, v_x_249_);
v___y_264_ = v___x_294_;
goto v___jp_263_;
}
default: LEAN_UNREACHABLE();
}
v___jp_263_:
{
lean_object* v___x_265_; lean_object* v___x_267_; 
v___x_265_ = lean_array_fset(v_xs_x27_262_, v_j_253_, v___y_264_);
lean_dec(v_j_253_);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 0, v___x_265_);
v___x_267_ = v___x_257_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
}
}
else
{
lean_object* v_ks_297_; lean_object* v_vs_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_316_; 
v_ks_297_ = lean_ctor_get(v_x_245_, 0);
v_vs_298_ = lean_ctor_get(v_x_245_, 1);
v_isSharedCheck_316_ = !lean_is_exclusive(v_x_245_);
if (v_isSharedCheck_316_ == 0)
{
v___x_300_ = v_x_245_;
v_isShared_301_ = v_isSharedCheck_316_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_vs_298_);
lean_inc(v_ks_297_);
lean_dec(v_x_245_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_316_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_303_; 
if (v_isShared_301_ == 0)
{
v___x_303_ = v___x_300_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_ks_297_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_vs_298_);
v___x_303_ = v_reuseFailAlloc_315_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
lean_object* v_newNode_304_; size_t v___x_305_; uint8_t v___x_306_; 
v_newNode_304_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(v___x_303_, v_x_248_, v_x_249_);
v___x_305_ = ((size_t)7ULL);
v___x_306_ = lean_usize_dec_le(v___x_305_, v_x_247_);
if (v___x_306_ == 0)
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_307_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_304_);
v___x_308_ = lean_unsigned_to_nat(4u);
v___x_309_ = lean_nat_dec_lt(v___x_307_, v___x_308_);
lean_dec(v___x_307_);
if (v___x_309_ == 0)
{
lean_object* v_ks_310_; lean_object* v_vs_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v_ks_310_ = lean_ctor_get(v_newNode_304_, 0);
lean_inc_ref(v_ks_310_);
v_vs_311_ = lean_ctor_get(v_newNode_304_, 1);
lean_inc_ref(v_vs_311_);
lean_dec_ref(v_newNode_304_);
v___x_312_ = lean_unsigned_to_nat(0u);
v___x_313_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0);
v___x_314_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(v_x_247_, v_ks_310_, v_vs_311_, v___x_312_, v___x_313_);
lean_dec_ref(v_vs_311_);
lean_dec_ref(v_ks_310_);
return v___x_314_;
}
else
{
return v_newNode_304_;
}
}
else
{
return v_newNode_304_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(size_t v_depth_317_, lean_object* v_keys_318_, lean_object* v_vals_319_, lean_object* v_i_320_, lean_object* v_entries_321_){
_start:
{
lean_object* v___x_322_; uint8_t v___x_323_; 
v___x_322_ = lean_array_get_size(v_keys_318_);
v___x_323_ = lean_nat_dec_lt(v_i_320_, v___x_322_);
if (v___x_323_ == 0)
{
lean_dec(v_i_320_);
return v_entries_321_;
}
else
{
lean_object* v_k_324_; lean_object* v_v_325_; uint64_t v___x_326_; size_t v_h_327_; size_t v___x_328_; lean_object* v___x_329_; size_t v___x_330_; size_t v___x_331_; size_t v___x_332_; size_t v_h_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v_k_324_ = lean_array_fget_borrowed(v_keys_318_, v_i_320_);
v_v_325_ = lean_array_fget_borrowed(v_vals_319_, v_i_320_);
v___x_326_ = l_Lean_instHashableMVarId_hash(v_k_324_);
v_h_327_ = lean_uint64_to_usize(v___x_326_);
v___x_328_ = ((size_t)5ULL);
v___x_329_ = lean_unsigned_to_nat(1u);
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_sub(v_depth_317_, v___x_330_);
v___x_332_ = lean_usize_mul(v___x_328_, v___x_331_);
v_h_333_ = lean_usize_shift_right(v_h_327_, v___x_332_);
v___x_334_ = lean_nat_add(v_i_320_, v___x_329_);
lean_dec(v_i_320_);
lean_inc(v_v_325_);
lean_inc(v_k_324_);
v___x_335_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_entries_321_, v_h_333_, v_depth_317_, v_k_324_, v_v_325_);
v_i_320_ = v___x_334_;
v_entries_321_ = v___x_335_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg___boxed(lean_object* v_depth_337_, lean_object* v_keys_338_, lean_object* v_vals_339_, lean_object* v_i_340_, lean_object* v_entries_341_){
_start:
{
size_t v_depth_boxed_342_; lean_object* v_res_343_; 
v_depth_boxed_342_ = lean_unbox_usize(v_depth_337_);
lean_dec(v_depth_337_);
v_res_343_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(v_depth_boxed_342_, v_keys_338_, v_vals_339_, v_i_340_, v_entries_341_);
lean_dec_ref(v_vals_339_);
lean_dec_ref(v_keys_338_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_x_344_, lean_object* v_x_345_, lean_object* v_x_346_, lean_object* v_x_347_, lean_object* v_x_348_){
_start:
{
size_t v_x_17837__boxed_349_; size_t v_x_17838__boxed_350_; lean_object* v_res_351_; 
v_x_17837__boxed_349_ = lean_unbox_usize(v_x_345_);
lean_dec(v_x_345_);
v_x_17838__boxed_350_ = lean_unbox_usize(v_x_346_);
lean_dec(v_x_346_);
v_res_351_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_x_344_, v_x_17837__boxed_349_, v_x_17838__boxed_350_, v_x_347_, v_x_348_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(lean_object* v_x_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
uint64_t v___x_355_; size_t v___x_356_; size_t v___x_357_; lean_object* v___x_358_; 
v___x_355_ = l_Lean_instHashableMVarId_hash(v_x_353_);
v___x_356_ = lean_uint64_to_usize(v___x_355_);
v___x_357_ = ((size_t)1ULL);
v___x_358_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_x_352_, v___x_356_, v___x_357_, v_x_353_, v_x_354_);
return v___x_358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(lean_object* v_mvarId_359_, lean_object* v_val_360_, lean_object* v___y_361_){
_start:
{
lean_object* v___x_363_; lean_object* v_mctx_364_; lean_object* v_cache_365_; lean_object* v_zetaDeltaFVarIds_366_; lean_object* v_postponed_367_; lean_object* v_diag_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_397_; 
v___x_363_ = lean_st_ref_take(v___y_361_);
v_mctx_364_ = lean_ctor_get(v___x_363_, 0);
v_cache_365_ = lean_ctor_get(v___x_363_, 1);
v_zetaDeltaFVarIds_366_ = lean_ctor_get(v___x_363_, 2);
v_postponed_367_ = lean_ctor_get(v___x_363_, 3);
v_diag_368_ = lean_ctor_get(v___x_363_, 4);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_397_ == 0)
{
v___x_370_ = v___x_363_;
v_isShared_371_ = v_isSharedCheck_397_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_diag_368_);
lean_inc(v_postponed_367_);
lean_inc(v_zetaDeltaFVarIds_366_);
lean_inc(v_cache_365_);
lean_inc(v_mctx_364_);
lean_dec(v___x_363_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_397_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v_depth_372_; lean_object* v_levelAssignDepth_373_; lean_object* v_lmvarCounter_374_; lean_object* v_mvarCounter_375_; lean_object* v_lDecls_376_; lean_object* v_decls_377_; lean_object* v_userNames_378_; lean_object* v_lAssignment_379_; lean_object* v_eAssignment_380_; lean_object* v_dAssignment_381_; lean_object* v_instanceTypedMVars_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_396_; 
v_depth_372_ = lean_ctor_get(v_mctx_364_, 0);
v_levelAssignDepth_373_ = lean_ctor_get(v_mctx_364_, 1);
v_lmvarCounter_374_ = lean_ctor_get(v_mctx_364_, 2);
v_mvarCounter_375_ = lean_ctor_get(v_mctx_364_, 3);
v_lDecls_376_ = lean_ctor_get(v_mctx_364_, 4);
v_decls_377_ = lean_ctor_get(v_mctx_364_, 5);
v_userNames_378_ = lean_ctor_get(v_mctx_364_, 6);
v_lAssignment_379_ = lean_ctor_get(v_mctx_364_, 7);
v_eAssignment_380_ = lean_ctor_get(v_mctx_364_, 8);
v_dAssignment_381_ = lean_ctor_get(v_mctx_364_, 9);
v_instanceTypedMVars_382_ = lean_ctor_get(v_mctx_364_, 10);
v_isSharedCheck_396_ = !lean_is_exclusive(v_mctx_364_);
if (v_isSharedCheck_396_ == 0)
{
v___x_384_ = v_mctx_364_;
v_isShared_385_ = v_isSharedCheck_396_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_instanceTypedMVars_382_);
lean_inc(v_dAssignment_381_);
lean_inc(v_eAssignment_380_);
lean_inc(v_lAssignment_379_);
lean_inc(v_userNames_378_);
lean_inc(v_decls_377_);
lean_inc(v_lDecls_376_);
lean_inc(v_mvarCounter_375_);
lean_inc(v_lmvarCounter_374_);
lean_inc(v_levelAssignDepth_373_);
lean_inc(v_depth_372_);
lean_dec(v_mctx_364_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_396_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_386_ = lean_box(0);
v___x_387_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(v_eAssignment_380_, v_mvarId_359_, v_val_360_);
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 8, v___x_387_);
v___x_389_ = v___x_384_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_depth_372_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_levelAssignDepth_373_);
lean_ctor_set(v_reuseFailAlloc_395_, 2, v_lmvarCounter_374_);
lean_ctor_set(v_reuseFailAlloc_395_, 3, v_mvarCounter_375_);
lean_ctor_set(v_reuseFailAlloc_395_, 4, v_lDecls_376_);
lean_ctor_set(v_reuseFailAlloc_395_, 5, v_decls_377_);
lean_ctor_set(v_reuseFailAlloc_395_, 6, v_userNames_378_);
lean_ctor_set(v_reuseFailAlloc_395_, 7, v_lAssignment_379_);
lean_ctor_set(v_reuseFailAlloc_395_, 8, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_395_, 9, v_dAssignment_381_);
lean_ctor_set(v_reuseFailAlloc_395_, 10, v_instanceTypedMVars_382_);
v___x_389_ = v_reuseFailAlloc_395_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_391_; 
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 0, v___x_389_);
v___x_391_ = v___x_370_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_cache_365_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v_zetaDeltaFVarIds_366_);
lean_ctor_set(v_reuseFailAlloc_394_, 3, v_postponed_367_);
lean_ctor_set(v_reuseFailAlloc_394_, 4, v_diag_368_);
v___x_391_ = v_reuseFailAlloc_394_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
lean_object* v___x_392_; uint8_t v_tag_393_; 
v___x_392_ = lean_st_ref_put(v___y_361_, v___x_391_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_386_, v_tag_393_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg___boxed(lean_object* v_mvarId_398_, lean_object* v_val_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v_res_402_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(v_mvarId_398_, v_val_399_, v___y_400_);
v_res_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_402_, 0, _res.v0);
}
lean_dec(v___y_400_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(lean_object* v_a_403_, lean_object* v_x_404_){
_start:
{
if (!lean_is_scalar(v_x_404_))
{
lean_object* v_key_406_; lean_object* v_value_407_; lean_object* v_tail_408_; uint8_t v___x_409_; 
v_key_406_ = lean_ctor_get(v_x_404_, 0);
v_value_407_ = lean_ctor_get(v_x_404_, 1);
v_tail_408_ = lean_ctor_get(v_x_404_, 2);
v___x_409_ = lean_nat_dec_eq(v_key_406_, v_a_403_);
if (v___x_409_ == 0)
{
v_x_404_ = v_tail_408_;
goto _start;
}
else
{
lean_object* v___x_411_; 
lean_inc(v_value_407_);
v___x_411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_411_, 0, v_value_407_);
return v___x_411_;
}
}
else
{
lean_object* v___x_405_; 
v___x_405_ = lean_box(0);
return v___x_405_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg___boxed(lean_object* v_a_412_, lean_object* v_x_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(v_a_412_, v_x_413_);
lean_dec(v_x_413_);
lean_dec(v_a_412_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(lean_object* v_m_415_, lean_object* v_a_416_){
_start:
{
lean_object* v_buckets_417_; lean_object* v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v_fold_422_; uint64_t v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v___x_429_; size_t v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v_buckets_417_ = lean_ctor_get(v_m_415_, 1);
v___x_418_ = lean_array_get_size(v_buckets_417_);
v___x_419_ = lean_uint64_of_nat(v_a_416_);
v___x_420_ = 32ULL;
v___x_421_ = lean_uint64_shift_right(v___x_419_, v___x_420_);
v_fold_422_ = lean_uint64_xor(v___x_419_, v___x_421_);
v___x_423_ = 16ULL;
v___x_424_ = lean_uint64_shift_right(v_fold_422_, v___x_423_);
v___x_425_ = lean_uint64_xor(v_fold_422_, v___x_424_);
v___x_426_ = lean_uint64_to_usize(v___x_425_);
v___x_427_ = lean_usize_of_nat(v___x_418_);
v___x_428_ = ((size_t)1ULL);
v___x_429_ = lean_usize_sub(v___x_427_, v___x_428_);
v___x_430_ = lean_usize_land(v___x_426_, v___x_429_);
v___x_431_ = lean_array_uget_borrowed(v_buckets_417_, v___x_430_);
v___x_432_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(v_a_416_, v___x_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg___boxed(lean_object* v_m_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(v_m_433_, v_a_434_);
lean_dec(v_a_434_);
lean_dec_ref(v_m_433_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(lean_object* v_msgData_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
lean_object* v___x_442_; lean_object* v_env_443_; uint8_t v___x_444_; lean_object* v_env_445_; lean_object* v___x_446_; lean_object* v_toCold_447_; lean_object* v_mctx_448_; lean_object* v_lctx_449_; lean_object* v_options_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v_tag_453_; 
v___x_442_ = lean_st_ref_get(v___y_440_);
v_env_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc_ref(v_env_443_);
lean_dec(v___x_442_);
v___x_444_ = 0;
v_env_445_ = l_Lean_Environment_setRecordingDeps(v_env_443_, v___x_444_);
v___x_446_ = lean_st_ref_get(v___y_438_);
v_toCold_447_ = lean_ctor_get(v___y_439_, 0);
v_mctx_448_ = lean_ctor_get(v___x_446_, 0);
lean_inc_ref(v_mctx_448_);
lean_dec(v___x_446_);
v_lctx_449_ = lean_ctor_get(v___y_437_, 2);
v_options_450_ = lean_ctor_get(v_toCold_447_, 2);
lean_inc_ref(v_options_450_);
lean_inc_ref(v_lctx_449_);
v___x_451_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_451_, 0, v_env_445_);
lean_ctor_set(v___x_451_, 1, v_mctx_448_);
lean_ctor_set(v___x_451_, 2, v_lctx_449_);
lean_ctor_set(v___x_451_, 3, v_options_450_);
v___x_452_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
lean_ctor_set(v___x_452_, 1, v_msgData_436_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_453_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_msgData_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
lean_object* v_res_460_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(v_msgData_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_);
v_res_460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_460_, 0, _res.v0);
}
lean_dec(v___y_458_);
lean_dec_ref(v___y_457_);
lean_dec(v___y_456_);
lean_dec_ref(v___y_455_);
return v_res_460_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(lean_object* v_opts_461_, lean_object* v_opt_462_){
_start:
{
lean_object* v_name_463_; lean_object* v_defValue_464_; lean_object* v_map_465_; lean_object* v___x_466_; 
v_name_463_ = lean_ctor_get(v_opt_462_, 0);
v_defValue_464_ = lean_ctor_get(v_opt_462_, 1);
v_map_465_ = lean_ctor_get(v_opts_461_, 0);
v___x_466_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_465_, v_name_463_);
if (!lean_is_scalar(v___x_466_))
{
lean_object* v_val_468_; 
v_val_468_ = lean_ctor_get(v___x_466_, 0);
lean_inc(v_val_468_);
lean_dec_ref_known(v___x_466_, 1);
if (lean_obj_tag(v_val_468_) == 1)
{
uint8_t v_v_469_; 
v_v_469_ = lean_ctor_get_uint8(v_val_468_, 0);
lean_dec_ref_known(v_val_468_, 0);
return v_v_469_;
}
else
{
uint8_t v___x_470_; 
lean_dec(v_val_468_);
v___x_470_ = lean_unbox(v_defValue_464_);
return v___x_470_;
}
}
else
{
uint8_t v___x_467_; 
v___x_467_ = lean_unbox(v_defValue_464_);
return v___x_467_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_opts_471_, lean_object* v_opt_472_){
_start:
{
uint8_t v_res_473_; lean_object* v_r_474_; 
v_res_473_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(v_opts_471_, v_opt_472_);
lean_dec_ref(v_opt_472_);
lean_dec_ref(v_opts_471_);
v_r_474_ = lean_box(v_res_473_);
return v_r_474_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0(uint8_t v_suppressElabErrors_483_, lean_object* v_x_484_){
_start:
{
if (lean_obj_tag(v_x_484_) == 1)
{
lean_object* v_pre_485_; 
v_pre_485_ = lean_ctor_get(v_x_484_, 0);
switch(lean_obj_tag(v_pre_485_))
{
case 1:
{
lean_object* v_pre_486_; 
v_pre_486_ = lean_ctor_get(v_pre_485_, 0);
switch(lean_obj_tag(v_pre_486_))
{
case 0:
{
lean_object* v_str_487_; lean_object* v_str_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v_str_487_ = lean_ctor_get(v_x_484_, 1);
v_str_488_ = lean_ctor_get(v_pre_485_, 1);
v___x_489_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__0));
v___x_490_ = lean_string_dec_eq(v_str_488_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_491_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1));
v___x_492_ = lean_string_dec_eq(v_str_488_, v___x_491_);
if (v___x_492_ == 0)
{
return v___x_492_;
}
else
{
lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_493_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__2));
v___x_494_ = lean_string_dec_eq(v_str_487_, v___x_493_);
if (v___x_494_ == 0)
{
return v___x_494_;
}
else
{
return v_suppressElabErrors_483_;
}
}
}
else
{
lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_495_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__3));
v___x_496_ = lean_string_dec_eq(v_str_487_, v___x_495_);
if (v___x_496_ == 0)
{
return v___x_496_;
}
else
{
return v_suppressElabErrors_483_;
}
}
}
case 1:
{
lean_object* v_pre_497_; 
v_pre_497_ = lean_ctor_get(v_pre_486_, 0);
if (lean_obj_tag(v_pre_497_) == 0)
{
lean_object* v_str_498_; lean_object* v_str_499_; lean_object* v_str_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v_str_498_ = lean_ctor_get(v_x_484_, 1);
v_str_499_ = lean_ctor_get(v_pre_485_, 1);
v_str_500_ = lean_ctor_get(v_pre_486_, 1);
v___x_501_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__4));
v___x_502_ = lean_string_dec_eq(v_str_500_, v___x_501_);
if (v___x_502_ == 0)
{
return v___x_502_;
}
else
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__5));
v___x_504_ = lean_string_dec_eq(v_str_499_, v___x_503_);
if (v___x_504_ == 0)
{
return v___x_504_;
}
else
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__6));
v___x_506_ = lean_string_dec_eq(v_str_498_, v___x_505_);
if (v___x_506_ == 0)
{
return v___x_506_;
}
else
{
return v_suppressElabErrors_483_;
}
}
}
}
else
{
uint8_t v___x_507_; 
v___x_507_ = 0;
return v___x_507_;
}
}
default: 
{
uint8_t v___x_508_; 
v___x_508_ = 0;
return v___x_508_;
}
}
}
case 0:
{
lean_object* v_str_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v_str_509_ = lean_ctor_get(v_x_484_, 1);
v___x_510_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__7));
v___x_511_ = lean_string_dec_eq(v_str_509_, v___x_510_);
if (v___x_511_ == 0)
{
return v___x_511_;
}
else
{
return v_suppressElabErrors_483_;
}
}
default: 
{
uint8_t v___x_512_; 
v___x_512_ = 0;
return v___x_512_;
}
}
}
else
{
uint8_t v___x_513_; 
v___x_513_ = 0;
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_514_, lean_object* v_x_515_){
_start:
{
uint8_t v_suppressElabErrors_boxed_516_; uint8_t v_res_517_; lean_object* v_r_518_; 
v_suppressElabErrors_boxed_516_ = lean_unbox(v_suppressElabErrors_514_);
v_res_517_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0(v_suppressElabErrors_boxed_516_, v_x_515_);
lean_dec(v_x_515_);
v_r_518_ = lean_box(v_res_517_);
return v_r_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(lean_object* v_ref_520_, lean_object* v_msgData_521_, uint8_t v_severity_522_, uint8_t v_isSilent_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
uint8_t v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; uint8_t v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v_toCold_537_; lean_object* v___y_538_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; uint8_t v___y_570_; uint8_t v___y_571_; uint8_t v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_588_; uint8_t v___y_589_; lean_object* v___y_590_; uint8_t v___y_591_; uint8_t v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; uint8_t v___y_598_; uint8_t v___y_599_; uint8_t v___x_609_; uint8_t v___y_611_; uint8_t v___x_617_; 
v___x_609_ = 2;
v___x_617_ = l_Lean_instBEqMessageSeverity_beq(v_severity_522_, v___x_609_);
if (v___x_617_ == 0)
{
v___y_611_ = v___x_617_;
goto v___jp_610_;
}
else
{
uint8_t v___x_618_; 
lean_inc_ref(v_msgData_521_);
v___x_618_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_521_);
if (v___x_618_ == 0)
{
v___y_611_ = v___x_618_;
goto v___jp_610_;
}
else
{
lean_object* v___x_619_; uint8_t v_tag_620_; 
lean_dec_ref(v_msgData_521_);
v___x_619_ = lean_box(0);
v_tag_620_ = 0;
struct lean_results_1 _res = {v___x_619_, v_tag_620_};
return _res;
}
}
v___jp_529_:
{
lean_object* v_currNamespace_539_; lean_object* v_openDecls_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v_env_545_; lean_object* v_nextMacroScope_546_; lean_object* v_ngen_547_; lean_object* v_auxDeclNGen_548_; lean_object* v_traceState_549_; lean_object* v_cache_550_; lean_object* v_recordedDeps_551_; lean_object* v_messages_552_; lean_object* v_infoState_553_; lean_object* v_snapshotTasks_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_565_; 
v_currNamespace_539_ = lean_ctor_get(v_toCold_537_, 4);
v_openDecls_540_ = lean_ctor_get(v_toCold_537_, 5);
lean_inc(v_openDecls_540_);
lean_inc(v_currNamespace_539_);
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v_currNamespace_539_);
lean_ctor_set(v___x_541_, 1, v_openDecls_540_);
v___x_542_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_542_, 0, v___x_541_);
lean_ctor_set(v___x_542_, 1, v___y_531_);
lean_inc_ref(v___y_532_);
lean_inc_ref(v___y_536_);
v___x_543_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_543_, 0, v___y_536_);
lean_ctor_set(v___x_543_, 1, v___y_534_);
lean_ctor_set(v___x_543_, 2, v___y_535_);
lean_ctor_set(v___x_543_, 3, v___y_532_);
lean_ctor_set(v___x_543_, 4, v___x_542_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*5, v___y_530_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*5 + 1, v___y_533_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*5 + 2, v_isSilent_523_);
v___x_544_ = lean_st_ref_take(v___y_538_);
v_env_545_ = lean_ctor_get(v___x_544_, 0);
v_nextMacroScope_546_ = lean_ctor_get(v___x_544_, 1);
v_ngen_547_ = lean_ctor_get(v___x_544_, 2);
v_auxDeclNGen_548_ = lean_ctor_get(v___x_544_, 3);
v_traceState_549_ = lean_ctor_get(v___x_544_, 4);
v_cache_550_ = lean_ctor_get(v___x_544_, 5);
v_recordedDeps_551_ = lean_ctor_get(v___x_544_, 6);
v_messages_552_ = lean_ctor_get(v___x_544_, 7);
v_infoState_553_ = lean_ctor_get(v___x_544_, 8);
v_snapshotTasks_554_ = lean_ctor_get(v___x_544_, 9);
v_isSharedCheck_565_ = !lean_is_exclusive(v___x_544_);
if (v_isSharedCheck_565_ == 0)
{
v___x_556_ = v___x_544_;
v_isShared_557_ = v_isSharedCheck_565_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_snapshotTasks_554_);
lean_inc(v_infoState_553_);
lean_inc(v_messages_552_);
lean_inc(v_recordedDeps_551_);
lean_inc(v_cache_550_);
lean_inc(v_traceState_549_);
lean_inc(v_auxDeclNGen_548_);
lean_inc(v_ngen_547_);
lean_inc(v_nextMacroScope_546_);
lean_inc(v_env_545_);
lean_dec(v___x_544_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_565_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_561_; 
v___x_558_ = lean_box(0);
v___x_559_ = l_Lean_MessageLog_add(v___x_543_, v_messages_552_);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 7, v___x_559_);
v___x_561_ = v___x_556_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v_env_545_);
lean_ctor_set(v_reuseFailAlloc_564_, 1, v_nextMacroScope_546_);
lean_ctor_set(v_reuseFailAlloc_564_, 2, v_ngen_547_);
lean_ctor_set(v_reuseFailAlloc_564_, 3, v_auxDeclNGen_548_);
lean_ctor_set(v_reuseFailAlloc_564_, 4, v_traceState_549_);
lean_ctor_set(v_reuseFailAlloc_564_, 5, v_cache_550_);
lean_ctor_set(v_reuseFailAlloc_564_, 6, v_recordedDeps_551_);
lean_ctor_set(v_reuseFailAlloc_564_, 7, v___x_559_);
lean_ctor_set(v_reuseFailAlloc_564_, 8, v_infoState_553_);
lean_ctor_set(v_reuseFailAlloc_564_, 9, v_snapshotTasks_554_);
v___x_561_ = v_reuseFailAlloc_564_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
lean_object* v___x_562_; uint8_t v_tag_563_; 
v___x_562_ = lean_st_ref_put(v___y_538_, v___x_561_);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_558_, v_tag_563_};
return _res;
}
}
}
v___jp_566_:
{
lean_object* v_fileName_575_; lean_object* v_fileMap_576_; lean_object* v___x_577_; lean_object* v___y_578_; uint8_t v___y_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v_fileName_575_ = lean_ctor_get(v___y_569_, 0);
v_fileMap_576_ = lean_ctor_get(v___y_569_, 1);
v___x_577_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_521_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(v___x_577_, v___y_524_, v___y_525_, v___y_526_, v___y_527_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_576_, 2);
v___x_580_ = l_Lean_FileMap_toPosition(v_fileMap_576_, v___y_573_);
lean_dec(v___y_573_);
v___x_581_ = l_Lean_FileMap_toPosition(v_fileMap_576_, v___y_574_);
lean_dec(v___y_574_);
v___x_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
v___x_583_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___closed__0));
if (v___y_571_ == 0)
{
lean_dec_ref(v___y_568_);
v___y_530_ = v___y_570_;
v___y_531_ = v___y_578_;
v___y_532_ = v___x_583_;
v___y_533_ = v___y_572_;
v___y_534_ = v___x_580_;
v___y_535_ = v___x_582_;
v___y_536_ = v_fileName_575_;
v_toCold_537_ = v___y_567_;
v___y_538_ = v___y_527_;
goto v___jp_529_;
}
else
{
uint8_t v___x_584_; 
lean_inc(v___y_578_);
v___x_584_ = l_Lean_MessageData_hasTag(v___y_568_, v___y_578_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; uint8_t v_tag_586_; 
lean_dec_ref_known(v___x_582_, 1);
lean_dec_ref(v___x_580_);
lean_dec(v___y_578_);
v___x_585_ = lean_box(0);
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
else
{
v___y_530_ = v___y_570_;
v___y_531_ = v___y_578_;
v___y_532_ = v___x_583_;
v___y_533_ = v___y_572_;
v___y_534_ = v___x_580_;
v___y_535_ = v___x_582_;
v___y_536_ = v_fileName_575_;
v_toCold_537_ = v___y_567_;
v___y_538_ = v___y_527_;
goto v___jp_529_;
}
}
}
v___jp_587_:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_Syntax_getTailPos_x3f(v___y_593_, v___y_591_);
lean_dec(v___y_593_);
if (!lean_is_scalar(v___x_595_))
{
lean_object* v_val_596_; 
v_val_596_ = lean_ctor_get(v___x_595_, 0);
lean_inc(v_val_596_);
lean_dec_ref_known(v___x_595_, 1);
v___y_567_ = v___y_588_;
v___y_568_ = v___y_590_;
v___y_569_ = v___y_588_;
v___y_570_ = v___y_591_;
v___y_571_ = v___y_589_;
v___y_572_ = v___y_592_;
v___y_573_ = v___y_594_;
v___y_574_ = v_val_596_;
goto v___jp_566_;
}
else
{
lean_inc(v___y_594_);
v___y_567_ = v___y_588_;
v___y_568_ = v___y_590_;
v___y_569_ = v___y_588_;
v___y_570_ = v___y_591_;
v___y_571_ = v___y_589_;
v___y_572_ = v___y_592_;
v___y_573_ = v___y_594_;
v___y_574_ = v___y_594_;
goto v___jp_566_;
}
}
v___jp_597_:
{
lean_object* v_toCold_600_; lean_object* v_ref_601_; uint8_t v_suppressElabErrors_602_; lean_object* v___x_603_; lean_object* v___f_604_; lean_object* v_ref_605_; lean_object* v___x_606_; 
v_toCold_600_ = lean_ctor_get(v___y_526_, 0);
v_ref_601_ = lean_ctor_get(v___y_526_, 2);
v_suppressElabErrors_602_ = lean_ctor_get_uint8(v___y_526_, sizeof(void*)*3 + 2);
v___x_603_ = lean_box(v_suppressElabErrors_602_);
v___f_604_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_604_, 0, v___x_603_);
v_ref_605_ = l_Lean_replaceRef(v_ref_520_, v_ref_601_);
v___x_606_ = l_Lean_Syntax_getPos_x3f(v_ref_605_, v___y_598_);
if (!lean_is_scalar(v___x_606_))
{
lean_object* v_val_608_; 
v_val_608_ = lean_ctor_get(v___x_606_, 0);
lean_inc(v_val_608_);
lean_dec_ref_known(v___x_606_, 1);
v___y_588_ = v_toCold_600_;
v___y_589_ = v_suppressElabErrors_602_;
v___y_590_ = v___f_604_;
v___y_591_ = v___y_598_;
v___y_592_ = v___y_599_;
v___y_593_ = v_ref_605_;
v___y_594_ = v_val_608_;
goto v___jp_587_;
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_unsigned_to_nat(0u);
v___y_588_ = v_toCold_600_;
v___y_589_ = v_suppressElabErrors_602_;
v___y_590_ = v___f_604_;
v___y_591_ = v___y_598_;
v___y_592_ = v___y_599_;
v___y_593_ = v_ref_605_;
v___y_594_ = v___x_607_;
goto v___jp_587_;
}
}
v___jp_610_:
{
uint8_t v___x_612_; uint8_t v___x_613_; 
v___x_612_ = 1;
v___x_613_ = l_Lean_instBEqMessageSeverity_beq(v_severity_522_, v___x_612_);
if (v___x_613_ == 0)
{
v___y_598_ = v___y_611_;
v___y_599_ = v_severity_522_;
goto v___jp_597_;
}
else
{
lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_614_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_526_);
v___x_615_ = l_Lean_warningAsError;
v___x_616_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(v___x_614_, v___x_615_);
lean_dec_ref(v___x_614_);
if (v___x_616_ == 0)
{
v___y_598_ = v___y_611_;
v___y_599_ = v_severity_522_;
goto v___jp_597_;
}
else
{
v___y_598_ = v___y_611_;
v___y_599_ = v___x_609_;
goto v___jp_597_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_ref_621_, lean_object* v_msgData_622_, lean_object* v_severity_623_, lean_object* v_isSilent_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_){
_start:
{
uint8_t v_severity_boxed_630_; uint8_t v_isSilent_boxed_631_; lean_object* v_res_632_; 
v_severity_boxed_630_ = lean_unbox(v_severity_623_);
v_isSilent_boxed_631_ = lean_unbox(v_isSilent_624_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_621_, v_msgData_622_, v_severity_boxed_630_, v_isSilent_boxed_631_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
lean_dec(v_ref_621_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(lean_object* v_msgData_633_, uint8_t v_severity_634_, uint8_t v_isSilent_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v_ref_643_; 
v_ref_643_ = lean_ctor_get(v___y_640_, 2);
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_643_, v_msgData_633_, v_severity_634_, v_isSilent_635_, v___y_638_, v___y_639_, v___y_640_, v___y_641_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7___boxed(lean_object* v_msgData_646_, lean_object* v_severity_647_, lean_object* v_isSilent_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
uint8_t v_severity_boxed_656_; uint8_t v_isSilent_boxed_657_; lean_object* v_res_658_; 
v_severity_boxed_656_ = lean_unbox(v_severity_647_);
v_isSilent_boxed_657_ = lean_unbox(v_isSilent_648_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(v_msgData_646_, v_severity_boxed_656_, v_isSilent_boxed_657_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(lean_object* v_msgData_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
uint8_t v___x_667_; uint8_t v___x_668_; 
v___x_667_ = 2;
v___x_668_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(v_msgData_659_, v___x_667_, v___x_668_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3___boxed(lean_object* v_msgData_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_res_679_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(v_msgData_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(lean_object* v_ref_680_, lean_object* v_msgData_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
uint8_t v___x_689_; uint8_t v___x_690_; 
v___x_689_ = 2;
v___x_690_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_680_, v_msgData_681_, v___x_689_, v___x_690_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2___boxed(lean_object* v_ref_693_, lean_object* v_msgData_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(v_ref_693_, v_msgData_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v_ref_693_);
return v_res_702_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0));
v___x_705_ = l_Lean_stringToMessageData(v___x_704_);
return v___x_705_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(lean_object* v_ex_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
if (lean_ptr_tag(v_ex_706_) == 0)
{
lean_object* v_ref_717_; lean_object* v_msg_718_; lean_object* v___y_719_; uint8_t v___y_720_; 
v_ref_717_ = lean_ctor_get(v_ex_706_, 0);
lean_inc(v_ref_717_);
v_msg_718_ = lean_ctor_get(v_ex_706_, 1);
lean_inc_ref(v_msg_718_);
lean_dec_ref_known(v_ex_706_, 2);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(v_ref_717_, v_msg_718_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
lean_dec(v_ref_717_);
struct lean_results_1 _res = {v___y_719_, v___y_720_};
return _res;
}
else
{
lean_object* v_id_721_; uint8_t v___x_722_; 
v_id_721_ = lean_ctor_get(v_ex_706_, 0);
lean_inc(v_id_721_);
v___x_722_ = l_Lean_Elab_isAbortExceptionId(v_id_721_);
if (v___x_722_ == 0)
{
uint8_t v___x_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_742_; 
v___x_723_ = l_Lean_Exception_isInterrupt(v_ex_706_);
v_isSharedCheck_742_ = !lean_is_exclusive(v_ex_706_);
if (v_isSharedCheck_742_ == 0)
{
lean_object* v_unused_743_; lean_object* v_unused_744_; 
v_unused_743_ = lean_ctor_get(v_ex_706_, 1);
lean_dec(v_unused_743_);
v_unused_744_ = lean_ctor_get(v_ex_706_, 0);
lean_dec(v_unused_744_);
v___x_725_ = v_ex_706_;
v_isShared_726_ = v_isSharedCheck_742_;
goto v_resetjp_724_;
}
else
{
lean_dec(v_ex_706_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_742_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
if (v___x_723_ == 0)
{
lean_object* v_ref_727_; lean_object* v___y_728_; uint8_t v___y_729_; 
v_ref_727_ = lean_ctor_get(v___y_711_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_721_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
lean_dec(v_id_721_);
if (v___y_729_ == 0)
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
lean_del_object(v___x_725_);
v___x_730_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1);
v___x_731_ = l_Lean_MessageData_ofName(v___y_728_);
v___x_732_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_730_);
lean_ctor_set(v___x_732_, 1, v___x_731_);
return l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(v___x_732_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
}
else
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_735_ = lean_io_error_to_string(v___y_728_);
v___x_736_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_736_, 0, v___x_735_);
v___x_737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
lean_inc(v_ref_727_);
if (v_isShared_726_ == 0)
{
lean_ctor_set_tag(v___x_725_, 0);
lean_ctor_set(v___x_725_, 1, v___x_737_);
lean_ctor_set(v___x_725_, 0, v_ref_727_);
v___x_739_ = v___x_725_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_ref_727_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v___x_737_);
v___x_739_ = v_reuseFailAlloc_741_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
uint8_t v_tag_740_; 
v_tag_740_ = 1;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
}
}
else
{
lean_del_object(v___x_725_);
lean_dec(v_id_721_);
goto v___jp_714_;
}
}
}
else
{
lean_dec_ref_known(v_ex_706_, 2);
lean_dec(v_id_721_);
goto v___jp_714_;
}
}
v___jp_714_:
{
lean_object* v___x_715_; uint8_t v_tag_716_; 
v___x_715_ = lean_box(0);
v_tag_716_ = 0;
struct lean_results_1 _res = {v___x_715_, v_tag_716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___boxed(lean_object* v_ex_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(v_ex_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
return v_res_753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_elabInvariant(lean_object* v_ctx_780_, lean_object* v_n_781_, lean_object* v_mv_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_){
_start:
{
lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v_a_797_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v_invariantAlts_828_; lean_object* v_termCtx_829_; lean_object* v_levelNames_830_; lean_object* v___x_831_; 
v_invariantAlts_828_ = lean_ctor_get(v_ctx_780_, 5);
lean_inc_ref(v_invariantAlts_828_);
v_termCtx_829_ = lean_ctor_get(v_ctx_780_, 6);
lean_inc_ref(v_termCtx_829_);
v_levelNames_830_ = lean_ctor_get(v_ctx_780_, 7);
lean_inc(v_levelNames_830_);
lean_dec_ref(v_ctx_780_);
v___x_831_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(v_invariantAlts_828_, v_n_781_);
lean_dec_ref(v_invariantAlts_828_);
if (lean_obj_tag(v___x_831_) == 1)
{
lean_object* v_val_832_; lean_object* v_fst_834_; lean_object* v_snd_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v___x_868_; uint8_t v___x_869_; 
v_val_832_ = lean_ctor_get(v___x_831_, 0);
lean_inc_n(v_val_832_, 2);
lean_dec_ref_known(v___x_831_, 1);
v___x_868_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3));
v___x_869_ = l_Lean_Syntax_isOfKind(v_val_832_, v___x_868_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; uint8_t v___x_871_; 
v___x_870_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5));
lean_inc(v_val_832_);
v___x_871_ = l_Lean_Syntax_isOfKind(v_val_832_, v___x_870_);
if (v___x_871_ == 0)
{
uint8_t v_tag_872_; lean_object* v___x_873_; 
lean_dec(v_val_832_);
lean_dec(v_levelNames_830_);
lean_dec_ref(v_termCtx_829_);
lean_dec(v_mv_782_);
v_tag_872_ = 0;
v___x_873_ = lean_box(v___x_871_);
struct lean_results_1 _res = {v___x_873_, v_tag_872_};
return _res;
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; uint8_t v___x_877_; 
v___x_874_ = lean_unsigned_to_nat(1u);
v___x_875_ = l_Lean_Syntax_getArg(v_val_832_, v___x_874_);
v___x_876_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7));
lean_inc(v___x_875_);
v___x_877_ = l_Lean_Syntax_isOfKind(v___x_875_, v___x_876_);
if (v___x_877_ == 0)
{
uint8_t v_tag_878_; lean_object* v___x_879_; 
lean_dec(v___x_875_);
lean_dec(v_val_832_);
lean_dec(v_levelNames_830_);
lean_dec_ref(v_termCtx_829_);
lean_dec(v_mv_782_);
v_tag_878_ = 0;
v___x_879_ = lean_box(v___x_877_);
struct lean_results_1 _res = {v___x_879_, v_tag_878_};
return _res;
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v_rhs_882_; lean_object* v_names_883_; 
v___x_880_ = l_Lean_Syntax_getArg(v___x_875_, v___x_874_);
lean_dec(v___x_875_);
v___x_881_ = lean_unsigned_to_nat(3u);
v_rhs_882_ = l_Lean_Syntax_getArg(v_val_832_, v___x_881_);
v_names_883_ = l_Lean_Syntax_getArgs(v___x_880_);
lean_dec(v___x_880_);
v_fst_834_ = v_names_883_;
v_snd_835_ = v_rhs_882_;
v___y_836_ = v_a_783_;
v___y_837_ = v_a_784_;
v___y_838_ = v_a_785_;
v___y_839_ = v_a_786_;
v___y_840_ = v_a_787_;
v___y_841_ = v_a_788_;
goto v___jp_833_;
}
}
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_884_ = lean_unsigned_to_nat(0u);
v___x_885_ = l_Lean_Syntax_getArg(v_val_832_, v___x_884_);
v___x_886_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9));
v___x_887_ = l_Lean_Syntax_isOfKind(v___x_885_, v___x_886_);
if (v___x_887_ == 0)
{
uint8_t v_tag_888_; lean_object* v___x_889_; 
lean_dec(v_val_832_);
lean_dec(v_levelNames_830_);
lean_dec_ref(v_termCtx_829_);
lean_dec(v_mv_782_);
v_tag_888_ = 0;
v___x_889_ = lean_box(v___x_887_);
struct lean_results_1 _res = {v___x_889_, v_tag_888_};
return _res;
}
else
{
lean_object* v___x_890_; lean_object* v_rhs_891_; lean_object* v___x_892_; 
v___x_890_ = lean_unsigned_to_nat(1u);
v_rhs_891_ = l_Lean_Syntax_getArg(v_val_832_, v___x_890_);
v___x_892_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10));
v_fst_834_ = v___x_892_;
v_snd_835_ = v_rhs_891_;
v___y_836_ = v_a_783_;
v___y_837_ = v_a_784_;
v___y_838_ = v_a_785_;
v___y_839_ = v_a_786_;
v___y_840_ = v_a_787_;
v___y_841_ = v_a_788_;
goto v___jp_833_;
}
}
v___jp_833_:
{
lean_object* v___x_842_; uint8_t v_transparency_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v_elabRhs_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; uint8_t v___x_852_; 
v___x_842_ = l_Lean_Meta_Context_config(v___y_838_);
v_transparency_843_ = lean_ctor_get_uint8(v___x_842_, 9);
lean_dec_ref(v___x_842_);
v___x_844_ = lean_unsigned_to_nat(1u);
v___x_845_ = l_Lean_Syntax_getArg(v_val_832_, v___x_844_);
lean_dec(v_val_832_);
lean_inc(v_mv_782_);
v_elabRhs_846_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1___boxed), 11, 4);
lean_closure_set(v_elabRhs_846_, 0, v___x_845_);
lean_closure_set(v_elabRhs_846_, 1, v_mv_782_);
lean_closure_set(v_elabRhs_846_, 2, v_fst_834_);
lean_closure_set(v_elabRhs_846_, 3, v_snd_835_);
v___x_847_ = lean_box(1);
v___x_848_ = lean_box(0);
v___x_849_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_850_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_850_, 0, v_levelNames_830_);
lean_ctor_set(v___x_850_, 1, v___x_847_);
lean_ctor_set(v___x_850_, 2, v___x_848_);
lean_ctor_set(v___x_850_, 3, v___x_848_);
lean_ctor_set(v___x_850_, 4, v___x_848_);
lean_ctor_set(v___x_850_, 5, v___x_847_);
lean_ctor_set(v___x_850_, 6, v___x_848_);
lean_ctor_set(v___x_850_, 7, v___x_847_);
lean_ctor_set(v___x_850_, 8, v___x_849_);
v___x_851_ = 1;
v___x_852_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_843_, v___x_851_);
if (v___x_852_ == 0)
{
lean_object* v_keyedConfig_853_; uint8_t v_trackZetaDelta_854_; lean_object* v_zetaDeltaSet_855_; lean_object* v_lctx_856_; lean_object* v_localInstances_857_; lean_object* v_defEqCtx_x3f_858_; lean_object* v_synthPendingDepth_859_; lean_object* v_customCanUnfoldPredicate_x3f_860_; uint8_t v_univApprox_861_; uint8_t v_inTypeClassResolution_862_; uint8_t v_cacheInferType_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_keyedConfig_853_ = lean_ctor_get(v___y_838_, 0);
v_trackZetaDelta_854_ = lean_ctor_get_uint8(v___y_838_, sizeof(void*)*7);
v_zetaDeltaSet_855_ = lean_ctor_get(v___y_838_, 1);
v_lctx_856_ = lean_ctor_get(v___y_838_, 2);
v_localInstances_857_ = lean_ctor_get(v___y_838_, 3);
v_defEqCtx_x3f_858_ = lean_ctor_get(v___y_838_, 4);
v_synthPendingDepth_859_ = lean_ctor_get(v___y_838_, 5);
v_customCanUnfoldPredicate_x3f_860_ = lean_ctor_get(v___y_838_, 6);
v_univApprox_861_ = lean_ctor_get_uint8(v___y_838_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_862_ = lean_ctor_get_uint8(v___y_838_, sizeof(void*)*7 + 2);
v_cacheInferType_863_ = lean_ctor_get_uint8(v___y_838_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_853_);
v___x_864_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_851_, v_keyedConfig_853_);
lean_inc(v_customCanUnfoldPredicate_x3f_860_);
lean_inc(v_synthPendingDepth_859_);
lean_inc(v_defEqCtx_x3f_858_);
lean_inc_ref(v_localInstances_857_);
lean_inc_ref(v_lctx_856_);
lean_inc(v_zetaDeltaSet_855_);
v___x_865_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v_zetaDeltaSet_855_);
lean_ctor_set(v___x_865_, 2, v_lctx_856_);
lean_ctor_set(v___x_865_, 3, v_localInstances_857_);
lean_ctor_set(v___x_865_, 4, v_defEqCtx_x3f_858_);
lean_ctor_set(v___x_865_, 5, v_synthPendingDepth_859_);
lean_ctor_set(v___x_865_, 6, v_customCanUnfoldPredicate_x3f_860_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*7, v_trackZetaDelta_854_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*7 + 1, v_univApprox_861_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*7 + 2, v_inTypeClassResolution_862_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*7 + 3, v_cacheInferType_863_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(v_elabRhs_846_, v_termCtx_829_, v___x_850_, v___y_836_, v___y_837_, v___x_865_, v___y_839_, v___y_840_, v___y_841_);
v___x_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_866_, 0, _res.v0);
}
lean_dec_ref_known(v___x_865_, 7);
v___y_808_ = v___y_838_;
v___y_809_ = v___y_837_;
v___y_810_ = v___y_840_;
v___y_811_ = v___y_836_;
v___y_812_ = v___y_841_;
v___y_813_ = v___y_839_;
v___y_814_ = v___x_866_;
goto v___jp_807_;
}
else
{
lean_object* v___x_867_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(v_elabRhs_846_, v_termCtx_829_, v___x_850_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_);
v___x_867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_867_, 0, _res.v0);
}
v___y_808_ = v___y_838_;
v___y_809_ = v___y_837_;
v___y_810_ = v___y_840_;
v___y_811_ = v___y_836_;
v___y_812_ = v___y_841_;
v___y_813_ = v___y_839_;
v___y_814_ = v___x_867_;
goto v___jp_807_;
}
}
}
else
{
uint8_t v___x_893_; uint8_t v_tag_894_; lean_object* v___x_895_; 
lean_dec(v___x_831_);
lean_dec(v_levelNames_830_);
lean_dec_ref(v_termCtx_829_);
lean_dec(v_mv_782_);
v___x_893_ = 0;
v_tag_894_ = 0;
v___x_895_ = lean_box(v___x_893_);
struct lean_results_1 _res = {v___x_895_, v_tag_894_};
return _res;
}
v___jp_790_:
{
uint8_t v___x_798_; 
v___x_798_ = l_Lean_Exception_isInterrupt(v_a_797_);
if (v___x_798_ == 0)
{
uint8_t v___x_799_; 
lean_inc_ref(v_a_797_);
v___x_799_ = l_Lean_Exception_isRuntime(v_a_797_);
if (v___x_799_ == 0)
{
lean_object* v___y_800_; uint8_t v___y_801_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(v_a_797_, v___y_794_, v___y_792_, v___y_791_, v___y_796_, v___y_793_, v___y_795_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
if (v___y_801_ == 0)
{
uint8_t v_tag_802_; lean_object* v___x_803_; 
lean_dec(v___y_800_);
v_tag_802_ = 0;
v___x_803_ = lean_box(v___x_799_);
struct lean_results_1 _res = {v___x_803_, v_tag_802_};
return _res;
}
else
{
uint8_t v_tag_804_; 
v_tag_804_ = 1;
struct lean_results_1 _res = {v___y_800_, v_tag_804_};
return _res;
}
}
else
{
uint8_t v_tag_805_; 
v_tag_805_ = 1;
struct lean_results_1 _res = {v_a_797_, v_tag_805_};
return _res;
}
}
else
{
uint8_t v_tag_806_; 
v_tag_806_ = 1;
struct lean_results_1 _res = {v_a_797_, v_tag_806_};
return _res;
}
}
v___jp_807_:
{
if (lean_ptr_tag(v___y_814_) == 0)
{
lean_object* v_a_815_; lean_object* v___y_816_; uint8_t v___y_817_; lean_object* v___y_818_; uint8_t v___y_819_; 
v_a_815_ = lean_ctor_get(v___y_814_, 0);
lean_inc(v_a_815_);
lean_dec_ref_known(v___y_814_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(v_a_815_, v___y_813_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_816_, v___y_808_, v___y_813_, v___y_810_, v___y_812_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
lean_object* v___y_820_; uint8_t v___y_821_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_818_, v___y_811_, v___y_809_, v___y_808_, v___y_813_, v___y_810_, v___y_812_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
if (v___y_821_ == 0)
{
lean_object* v___y_822_; uint8_t v___y_823_; uint8_t v___x_824_; uint8_t v_tag_825_; lean_object* v___x_826_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(v_mv_782_, v___y_820_, v___y_813_);
v___y_822_ = _res.v0;
v___y_823_ = _res.v1;
}
lean_dec(v___y_822_);
v___x_824_ = 1;
v_tag_825_ = 0;
v___x_826_ = lean_box(v___x_824_);
struct lean_results_1 _res = {v___x_826_, v_tag_825_};
return _res;
}
else
{
lean_dec(v_mv_782_);
v___y_791_ = v___y_808_;
v___y_792_ = v___y_809_;
v___y_793_ = v___y_810_;
v___y_794_ = v___y_811_;
v___y_795_ = v___y_812_;
v___y_796_ = v___y_813_;
v_a_797_ = v___y_820_;
goto v___jp_790_;
}
}
else
{
lean_dec(v_mv_782_);
v___y_791_ = v___y_808_;
v___y_792_ = v___y_809_;
v___y_793_ = v___y_810_;
v___y_794_ = v___y_811_;
v___y_795_ = v___y_812_;
v___y_796_ = v___y_813_;
v_a_797_ = v___y_818_;
goto v___jp_790_;
}
}
else
{
lean_object* v_a_827_; 
lean_dec(v_mv_782_);
v_a_827_ = lean_ctor_get(v___y_814_, 0);
lean_inc(v_a_827_);
lean_dec_ref_known(v___y_814_, 1);
v___y_791_ = v___y_808_;
v___y_792_ = v___y_809_;
v___y_793_ = v___y_810_;
v___y_794_ = v___y_811_;
v___y_795_ = v___y_812_;
v___y_796_ = v___y_813_;
v_a_797_ = v_a_827_;
goto v___jp_790_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___boxed(lean_object* v_ctx_896_, lean_object* v_n_897_, lean_object* v_mv_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_){
_start:
{
lean_object* v_res_906_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant(v_ctx_896_, v_n_897_, v_mv_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
lean_dec(v_n_897_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0(lean_object* v_00_u03b2_907_, lean_object* v_m_908_, lean_object* v_a_909_){
_start:
{
lean_object* v___x_910_; 
v___x_910_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(v_m_908_, v_a_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___boxed(lean_object* v_00_u03b2_911_, lean_object* v_m_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0(v_00_u03b2_911_, v_m_912_, v_a_913_);
lean_dec(v_a_913_);
lean_dec_ref(v_m_912_);
return v_res_914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3(lean_object* v_mvarId_915_, lean_object* v_val_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(v_mvarId_915_, v_val_916_, v___y_920_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___boxed(lean_object* v_mvarId_926_, lean_object* v_val_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
lean_object* v_res_935_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3(v_mvarId_926_, v_val_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_);
v_res_935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_935_, 0, _res.v0);
}
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
lean_dec_ref(v___y_930_);
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0(lean_object* v_00_u03b2_936_, lean_object* v_a_937_, lean_object* v_x_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(v_a_937_, v_x_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___boxed(lean_object* v_00_u03b2_940_, lean_object* v_a_941_, lean_object* v_x_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0(v_00_u03b2_940_, v_a_941_, v_x_942_);
lean_dec(v_x_942_);
lean_dec(v_a_941_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6(lean_object* v_00_u03b2_944_, lean_object* v_x_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
lean_object* v___x_948_; 
v___x_948_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(v_x_945_, v_x_946_, v_x_947_);
return v___x_948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5(lean_object* v_ref_949_, lean_object* v_msgData_950_, uint8_t v_severity_951_, uint8_t v_isSilent_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_949_, v_msgData_950_, v_severity_951_, v_isSilent_952_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___boxed(lean_object* v_ref_962_, lean_object* v_msgData_963_, lean_object* v_severity_964_, lean_object* v_isSilent_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_){
_start:
{
uint8_t v_severity_boxed_973_; uint8_t v_isSilent_boxed_974_; lean_object* v_res_975_; 
v_severity_boxed_973_ = lean_unbox(v_severity_964_);
v_isSilent_boxed_974_ = lean_unbox(v_isSilent_965_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5(v_ref_962_, v_msgData_963_, v_severity_boxed_973_, v_isSilent_boxed_974_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
v_res_975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_975_, 0, _res.v0);
}
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec(v_ref_962_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_976_, lean_object* v_x_977_, size_t v_x_978_, size_t v_x_979_, lean_object* v_x_980_, lean_object* v_x_981_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_x_977_, v_x_978_, v_x_979_, v_x_980_, v_x_981_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_983_, lean_object* v_x_984_, lean_object* v_x_985_, lean_object* v_x_986_, lean_object* v_x_987_, lean_object* v_x_988_){
_start:
{
size_t v_x_18927__boxed_989_; size_t v_x_18928__boxed_990_; lean_object* v_res_991_; 
v_x_18927__boxed_989_ = lean_unbox_usize(v_x_985_);
lean_dec(v_x_985_);
v_x_18928__boxed_990_ = lean_unbox_usize(v_x_986_);
lean_dec(v_x_986_);
v_res_991_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10(v_00_u03b2_983_, v_x_984_, v_x_18927__boxed_989_, v_x_18928__boxed_990_, v_x_987_, v_x_988_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13(lean_object* v_00_u03b2_992_, lean_object* v_n_993_, lean_object* v_k_994_, lean_object* v_v_995_){
_start:
{
lean_object* v___x_996_; 
v___x_996_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(v_n_993_, v_k_994_, v_v_995_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14(lean_object* v_00_u03b2_997_, size_t v_depth_998_, lean_object* v_keys_999_, lean_object* v_vals_1000_, lean_object* v_heq_1001_, lean_object* v_i_1002_, lean_object* v_entries_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(v_depth_998_, v_keys_999_, v_vals_1000_, v_i_1002_, v_entries_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___boxed(lean_object* v_00_u03b2_1005_, lean_object* v_depth_1006_, lean_object* v_keys_1007_, lean_object* v_vals_1008_, lean_object* v_heq_1009_, lean_object* v_i_1010_, lean_object* v_entries_1011_){
_start:
{
size_t v_depth_boxed_1012_; lean_object* v_res_1013_; 
v_depth_boxed_1012_ = lean_unbox_usize(v_depth_1006_);
lean_dec(v_depth_1006_);
v_res_1013_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14(v_00_u03b2_1005_, v_depth_boxed_1012_, v_keys_1007_, v_vals_1008_, v_heq_1009_, v_i_1010_, v_entries_1011_);
lean_dec_ref(v_vals_1008_);
lean_dec_ref(v_keys_1007_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14(lean_object* v_00_u03b2_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_, lean_object* v_x_1017_, lean_object* v_x_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(v_x_1015_, v_x_1016_, v_x_1017_, v_x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(lean_object* v___x_1020_, lean_object* v_as_x27_1021_, lean_object* v_b_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
if (!lean_is_scalar(v_as_x27_1021_))
{
lean_object* v_head_1033_; lean_object* v_tail_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_head_1033_ = lean_ctor_get(v_as_x27_1021_, 0);
v_tail_1034_ = lean_ctor_get(v_as_x27_1021_, 1);
lean_inc(v_head_1033_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_head_1033_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
uint8_t v___x_1037_; 
v___x_1037_ = l_Lean_Elab_Tactic_Do_SpecAttr_isSpecInvariantType(v___x_1020_, v___y_1035_);
lean_dec(v___y_1035_);
if (v___x_1037_ == 0)
{
lean_object* v___x_1038_; 
lean_inc(v_head_1033_);
v___x_1038_ = lean_array_push(v_b_1022_, v_head_1033_);
v_as_x27_1021_ = v_tail_1034_;
v_b_1022_ = v___x_1038_;
goto _start;
}
else
{
lean_object* v___x_1041_; lean_object* v_invariants_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v_specBackwardRuleCache_1047_; lean_object* v_wpSplitBackwardRuleCache_1048_; lean_object* v_assertionSplitBackwardRuleCache_1049_; lean_object* v_latticeBackwardRuleCache_1050_; lean_object* v_frameBackwardRuleCache_1051_; lean_object* v_rintroBackwardRuleCache_1052_; lean_object* v_frameDB_1053_; lean_object* v_invariants_1054_; lean_object* v_vcs_1055_; lean_object* v_simpState_1056_; lean_object* v_fuel_1057_; lean_object* v_pendingJoinPoints_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1079_; 
v___x_1041_ = lean_st_ref_get(v___y_1024_);
v_invariants_1042_ = lean_ctor_get(v___x_1041_, 7);
lean_inc_ref(v_invariants_1042_);
lean_dec(v___x_1041_);
v___x_1043_ = lean_array_get_size(v_invariants_1042_);
lean_dec_ref(v_invariants_1042_);
v___x_1044_ = lean_unsigned_to_nat(1u);
v___x_1045_ = lean_nat_add(v___x_1043_, v___x_1044_);
v___x_1046_ = lean_st_ref_take(v___y_1024_);
v_specBackwardRuleCache_1047_ = lean_ctor_get(v___x_1046_, 0);
v_wpSplitBackwardRuleCache_1048_ = lean_ctor_get(v___x_1046_, 1);
v_assertionSplitBackwardRuleCache_1049_ = lean_ctor_get(v___x_1046_, 2);
v_latticeBackwardRuleCache_1050_ = lean_ctor_get(v___x_1046_, 3);
v_frameBackwardRuleCache_1051_ = lean_ctor_get(v___x_1046_, 4);
v_rintroBackwardRuleCache_1052_ = lean_ctor_get(v___x_1046_, 5);
v_frameDB_1053_ = lean_ctor_get(v___x_1046_, 6);
v_invariants_1054_ = lean_ctor_get(v___x_1046_, 7);
v_vcs_1055_ = lean_ctor_get(v___x_1046_, 8);
v_simpState_1056_ = lean_ctor_get(v___x_1046_, 9);
v_fuel_1057_ = lean_ctor_get(v___x_1046_, 10);
v_pendingJoinPoints_1058_ = lean_ctor_get(v___x_1046_, 11);
v_isSharedCheck_1079_ = !lean_is_exclusive(v___x_1046_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_1060_ = v___x_1046_;
v_isShared_1061_ = v_isSharedCheck_1079_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_pendingJoinPoints_1058_);
lean_inc(v_fuel_1057_);
lean_inc(v_simpState_1056_);
lean_inc(v_vcs_1055_);
lean_inc(v_invariants_1054_);
lean_inc(v_frameDB_1053_);
lean_inc(v_rintroBackwardRuleCache_1052_);
lean_inc(v_frameBackwardRuleCache_1051_);
lean_inc(v_latticeBackwardRuleCache_1050_);
lean_inc(v_assertionSplitBackwardRuleCache_1049_);
lean_inc(v_wpSplitBackwardRuleCache_1048_);
lean_inc(v_specBackwardRuleCache_1047_);
lean_dec(v___x_1046_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1079_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1062_; lean_object* v___x_1064_; 
lean_inc(v_head_1033_);
v___x_1062_ = lean_array_push(v_invariants_1054_, v_head_1033_);
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 7, v___x_1062_);
v___x_1064_ = v___x_1060_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_specBackwardRuleCache_1047_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_wpSplitBackwardRuleCache_1048_);
lean_ctor_set(v_reuseFailAlloc_1078_, 2, v_assertionSplitBackwardRuleCache_1049_);
lean_ctor_set(v_reuseFailAlloc_1078_, 3, v_latticeBackwardRuleCache_1050_);
lean_ctor_set(v_reuseFailAlloc_1078_, 4, v_frameBackwardRuleCache_1051_);
lean_ctor_set(v_reuseFailAlloc_1078_, 5, v_rintroBackwardRuleCache_1052_);
lean_ctor_set(v_reuseFailAlloc_1078_, 6, v_frameDB_1053_);
lean_ctor_set(v_reuseFailAlloc_1078_, 7, v___x_1062_);
lean_ctor_set(v_reuseFailAlloc_1078_, 8, v_vcs_1055_);
lean_ctor_set(v_reuseFailAlloc_1078_, 9, v_simpState_1056_);
lean_ctor_set(v_reuseFailAlloc_1078_, 10, v_fuel_1057_);
lean_ctor_set(v_reuseFailAlloc_1078_, 11, v_pendingJoinPoints_1058_);
v___x_1064_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1065_; lean_object* v___y_1066_; uint8_t v___y_1067_; 
v___x_1065_ = lean_st_ref_put(v___y_1024_, v___x_1064_);
lean_inc(v_head_1033_);
lean_inc_ref(v___y_1023_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elabInvariant(v___y_1023_, v___x_1045_, v_head_1033_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
v___y_1066_ = _res.v0;
v___y_1067_ = _res.v1;
}
lean_dec(v___x_1045_);
if (v___y_1067_ == 0)
{
uint8_t v___x_1068_; 
v___x_1068_ = lean_unbox(v___y_1066_);
lean_dec(v___y_1066_);
if (v___x_1068_ == 0)
{
uint8_t v___x_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; 
v___x_1069_ = 2;
lean_inc(v_head_1033_);
{
struct lean_results_1 _res = l_Lean_MVarId_setKind___redArg(v_head_1033_, v___x_1069_, v___y_1028_);
v___y_1070_ = _res.v0;
v___y_1071_ = _res.v1;
}
if (v___y_1071_ == 0)
{
lean_dec(v___y_1070_);
v_as_x27_1021_ = v_tail_1034_;
goto _start;
}
else
{
uint8_t v_tag_1074_; 
lean_dec_ref(v_b_1022_);
v_tag_1074_ = 1;
struct lean_results_1 _res = {v___y_1070_, v_tag_1074_};
return _res;
}
}
else
{
v_as_x27_1021_ = v_tail_1034_;
goto _start;
}
}
else
{
uint8_t v_tag_1077_; 
lean_dec_ref(v_b_1022_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___y_1066_, v_tag_1077_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1080_; 
lean_dec_ref(v_b_1022_);
v_tag_1080_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1080_};
return _res;
}
}
else
{
uint8_t v_tag_1032_; 
v_tag_1032_ = 0;
struct lean_results_1 _res = {v_b_1022_, v_tag_1032_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg___boxed(lean_object* v___x_1081_, lean_object* v_as_x27_1082_, lean_object* v_b_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(v___x_1081_, v_as_x27_1082_, v_b_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
v_res_1093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1093_, 0, _res.v0);
}
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v_as_x27_1082_);
lean_dec_ref(v___x_1081_);
return v_res_1093_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(lean_object* v_subgoals_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v___x_1109_; lean_object* v_env_1110_; lean_object* v___x_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
v___x_1109_ = lean_st_ref_get(v_a_1107_);
v_env_1110_ = lean_ctor_get(v___x_1109_, 0);
lean_inc_ref(v_env_1110_);
lean_dec(v___x_1109_);
v___x_1111_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(v_env_1110_, v_subgoals_1096_, v___x_1111_, v_a_1097_, v_a_1098_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
lean_dec_ref(v_env_1110_);
struct lean_results_1 _res = {v___y_1112_, v___y_1113_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___boxed(lean_object* v_subgoals_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(v_subgoals_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v_a_1125_);
lean_dec_ref(v_a_1124_);
lean_dec(v_a_1123_);
lean_dec_ref(v_a_1122_);
lean_dec(v_a_1121_);
lean_dec_ref(v_a_1120_);
lean_dec(v_a_1119_);
lean_dec_ref(v_a_1118_);
lean_dec(v_a_1117_);
lean_dec(v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec(v_subgoals_1114_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0(lean_object* v___x_1128_, lean_object* v_as_1129_, lean_object* v_as_x27_1130_, lean_object* v_b_1131_, lean_object* v_a_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(v___x_1128_, v_as_x27_1130_, v_b_1131_, v___y_1133_, v___y_1134_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___boxed(lean_object** _args){
lean_object* v___x_1147_ = _args[0];
lean_object* v_as_1148_ = _args[1];
lean_object* v_as_x27_1149_ = _args[2];
lean_object* v_b_1150_ = _args[3];
lean_object* v_a_1151_ = _args[4];
lean_object* v___y_1152_ = _args[5];
lean_object* v___y_1153_ = _args[6];
lean_object* v___y_1154_ = _args[7];
lean_object* v___y_1155_ = _args[8];
lean_object* v___y_1156_ = _args[9];
lean_object* v___y_1157_ = _args[10];
lean_object* v___y_1158_ = _args[11];
lean_object* v___y_1159_ = _args[12];
lean_object* v___y_1160_ = _args[13];
lean_object* v___y_1161_ = _args[14];
lean_object* v___y_1162_ = _args[15];
lean_object* v___y_1163_ = _args[16];
_start:
{
lean_object* v_res_1164_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0(v___x_1147_, v_as_1148_, v_as_x27_1149_, v_b_1150_, v_a_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v_as_x27_1149_);
lean_dec(v_as_1148_);
lean_dec_ref(v___x_1147_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_emitVC(lean_object* v_scope_1166_, lean_object* v_goal_1167_, lean_object* v_reason_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v_goal_1182_; lean_object* v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___y_1188_; lean_object* v___y_1189_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___y_1193_; lean_object* v_goal_1244_; lean_object* v_toGoalState_1245_; lean_object* v_mvarId_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v_toGoalState_1266_; lean_object* v_mvarId_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1291_; 
v_toGoalState_1266_ = lean_ctor_get(v_goal_1167_, 0);
v_mvarId_1267_ = lean_ctor_get(v_goal_1167_, 1);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_goal_1167_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1269_ = v_goal_1167_;
v_isShared_1270_ = v_isSharedCheck_1291_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_mvarId_1267_);
lean_inc(v_toGoalState_1266_);
lean_dec(v_goal_1167_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1291_;
goto v_resetjp_1268_;
}
v___jp_1181_:
{
lean_object* v___y_1194_; uint8_t v___y_1195_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(v_goal_1182_, v___y_1183_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v___y_1194_ = _res.v0;
v___y_1195_ = _res.v1;
}
if (v___y_1195_ == 0)
{
lean_object* v_toGoalState_1196_; uint8_t v_inconsistent_1197_; 
v_toGoalState_1196_ = lean_ctor_get(v___y_1194_, 0);
lean_inc_ref(v_toGoalState_1196_);
v_inconsistent_1197_ = lean_ctor_get_uint8(v_toGoalState_1196_, sizeof(void*)*22 + 8);
if (v_inconsistent_1197_ == 0)
{
lean_object* v_mvarId_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1238_; 
v_mvarId_1198_ = lean_ctor_get(v___y_1194_, 1);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___y_1194_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; 
v_unused_1239_ = lean_ctor_get(v___y_1194_, 0);
lean_dec(v_unused_1239_);
v___x_1200_ = v___y_1194_;
v_isShared_1201_ = v_isSharedCheck_1238_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_mvarId_1198_);
lean_dec(v___y_1194_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1238_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___y_1202_; uint8_t v___y_1203_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_cleanupVC(v_mvarId_1198_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v___y_1202_ = _res.v0;
v___y_1203_ = _res.v1;
}
if (v___y_1203_ == 0)
{
if (lean_obj_tag(v___y_1202_) == 1)
{
lean_object* v_val_1204_; uint8_t v___x_1205_; lean_object* v___y_1206_; uint8_t v___y_1207_; 
v_val_1204_ = lean_ctor_get(v___y_1202_, 0);
lean_inc_n(v_val_1204_, 2);
lean_dec_ref_known(v___y_1202_, 1);
v___x_1205_ = 2;
{
struct lean_results_1 _res = l_Lean_MVarId_setKind___redArg(v_val_1204_, v___x_1205_, v___y_1191_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
if (v___y_1207_ == 0)
{
lean_object* v___x_1208_; lean_object* v_specBackwardRuleCache_1209_; lean_object* v_wpSplitBackwardRuleCache_1210_; lean_object* v_assertionSplitBackwardRuleCache_1211_; lean_object* v_latticeBackwardRuleCache_1212_; lean_object* v_frameBackwardRuleCache_1213_; lean_object* v_rintroBackwardRuleCache_1214_; lean_object* v_frameDB_1215_; lean_object* v_invariants_1216_; lean_object* v_vcs_1217_; lean_object* v_simpState_1218_; lean_object* v_fuel_1219_; lean_object* v_pendingJoinPoints_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1234_; 
lean_dec(v___y_1206_);
v___x_1208_ = lean_st_ref_take(v___y_1184_);
v_specBackwardRuleCache_1209_ = lean_ctor_get(v___x_1208_, 0);
v_wpSplitBackwardRuleCache_1210_ = lean_ctor_get(v___x_1208_, 1);
v_assertionSplitBackwardRuleCache_1211_ = lean_ctor_get(v___x_1208_, 2);
v_latticeBackwardRuleCache_1212_ = lean_ctor_get(v___x_1208_, 3);
v_frameBackwardRuleCache_1213_ = lean_ctor_get(v___x_1208_, 4);
v_rintroBackwardRuleCache_1214_ = lean_ctor_get(v___x_1208_, 5);
v_frameDB_1215_ = lean_ctor_get(v___x_1208_, 6);
v_invariants_1216_ = lean_ctor_get(v___x_1208_, 7);
v_vcs_1217_ = lean_ctor_get(v___x_1208_, 8);
v_simpState_1218_ = lean_ctor_get(v___x_1208_, 9);
v_fuel_1219_ = lean_ctor_get(v___x_1208_, 10);
v_pendingJoinPoints_1220_ = lean_ctor_get(v___x_1208_, 11);
v_isSharedCheck_1234_ = !lean_is_exclusive(v___x_1208_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1222_ = v___x_1208_;
v_isShared_1223_ = v_isSharedCheck_1234_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_pendingJoinPoints_1220_);
lean_inc(v_fuel_1219_);
lean_inc(v_simpState_1218_);
lean_inc(v_vcs_1217_);
lean_inc(v_invariants_1216_);
lean_inc(v_frameDB_1215_);
lean_inc(v_rintroBackwardRuleCache_1214_);
lean_inc(v_frameBackwardRuleCache_1213_);
lean_inc(v_latticeBackwardRuleCache_1212_);
lean_inc(v_assertionSplitBackwardRuleCache_1211_);
lean_inc(v_wpSplitBackwardRuleCache_1210_);
lean_inc(v_specBackwardRuleCache_1209_);
lean_dec(v___x_1208_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1234_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___x_1224_; lean_object* v___x_1226_; 
v___x_1224_ = lean_box(0);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v_val_1204_);
v___x_1226_ = v___x_1200_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_toGoalState_1196_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_val_1204_);
v___x_1226_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
lean_object* v___x_1227_; lean_object* v___x_1229_; 
v___x_1227_ = lean_array_push(v_vcs_1217_, v___x_1226_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 8, v___x_1227_);
v___x_1229_ = v___x_1222_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_specBackwardRuleCache_1209_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_wpSplitBackwardRuleCache_1210_);
lean_ctor_set(v_reuseFailAlloc_1232_, 2, v_assertionSplitBackwardRuleCache_1211_);
lean_ctor_set(v_reuseFailAlloc_1232_, 3, v_latticeBackwardRuleCache_1212_);
lean_ctor_set(v_reuseFailAlloc_1232_, 4, v_frameBackwardRuleCache_1213_);
lean_ctor_set(v_reuseFailAlloc_1232_, 5, v_rintroBackwardRuleCache_1214_);
lean_ctor_set(v_reuseFailAlloc_1232_, 6, v_frameDB_1215_);
lean_ctor_set(v_reuseFailAlloc_1232_, 7, v_invariants_1216_);
lean_ctor_set(v_reuseFailAlloc_1232_, 8, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1232_, 9, v_simpState_1218_);
lean_ctor_set(v_reuseFailAlloc_1232_, 10, v_fuel_1219_);
lean_ctor_set(v_reuseFailAlloc_1232_, 11, v_pendingJoinPoints_1220_);
v___x_1229_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
lean_object* v___x_1230_; uint8_t v_tag_1231_; 
v___x_1230_ = lean_st_ref_put(v___y_1184_, v___x_1229_);
v_tag_1231_ = 0;
struct lean_results_1 _res = {v___x_1224_, v_tag_1231_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_1204_);
lean_del_object(v___x_1200_);
lean_dec_ref(v_toGoalState_1196_);
struct lean_results_1 _res = {v___y_1206_, v___y_1207_};
return _res;
}
}
else
{
lean_object* v___x_1235_; uint8_t v_tag_1236_; 
lean_dec(v___y_1202_);
lean_del_object(v___x_1200_);
lean_dec_ref(v_toGoalState_1196_);
v___x_1235_ = lean_box(0);
v_tag_1236_ = 0;
struct lean_results_1 _res = {v___x_1235_, v_tag_1236_};
return _res;
}
}
else
{
uint8_t v_tag_1237_; 
lean_del_object(v___x_1200_);
lean_dec_ref(v_toGoalState_1196_);
v_tag_1237_ = 1;
struct lean_results_1 _res = {v___y_1202_, v_tag_1237_};
return _res;
}
}
}
else
{
lean_object* v___x_1240_; uint8_t v_tag_1241_; 
lean_dec_ref(v_toGoalState_1196_);
lean_dec(v___y_1194_);
v___x_1240_ = lean_box(0);
v_tag_1241_ = 0;
struct lean_results_1 _res = {v___x_1240_, v_tag_1241_};
return _res;
}
}
else
{
uint8_t v_tag_1242_; 
v_tag_1242_ = 1;
struct lean_results_1 _res = {v___y_1194_, v_tag_1242_};
return _res;
}
}
v___jp_1243_:
{
lean_object* v___x_1258_; lean_object* v___y_1259_; uint8_t v___y_1260_; 
v___x_1258_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_emitVC___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(v_scope_1166_, v___x_1258_, v_mvarId_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_);
v___y_1259_ = _res.v0;
v___y_1260_ = _res.v1;
}
if (v___y_1260_ == 0)
{
if (!lean_is_scalar(v___y_1259_))
{
lean_object* v_mvarId_1263_; lean_object* v___x_1264_; 
lean_dec_ref(v_goal_1244_);
v_mvarId_1263_ = lean_ctor_get(v___y_1259_, 0);
lean_inc(v_mvarId_1263_);
lean_dec_ref_known(v___y_1259_, 1);
v___x_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1264_, 0, v_toGoalState_1245_);
lean_ctor_set(v___x_1264_, 1, v_mvarId_1263_);
v_goal_1182_ = v___x_1264_;
v___y_1183_ = v___y_1247_;
v___y_1184_ = v___y_1248_;
v___y_1185_ = v___y_1249_;
v___y_1186_ = v___y_1250_;
v___y_1187_ = v___y_1251_;
v___y_1188_ = v___y_1252_;
v___y_1189_ = v___y_1253_;
v___y_1190_ = v___y_1254_;
v___y_1191_ = v___y_1255_;
v___y_1192_ = v___y_1256_;
v___y_1193_ = v___y_1257_;
goto v___jp_1181_;
}
else
switch(lean_unbox(v___y_1259_))
{
case 0:
{
lean_dec_ref(v_toGoalState_1245_);
v_goal_1182_ = v_goal_1244_;
v___y_1183_ = v___y_1247_;
v___y_1184_ = v___y_1248_;
v___y_1185_ = v___y_1249_;
v___y_1186_ = v___y_1250_;
v___y_1187_ = v___y_1251_;
v___y_1188_ = v___y_1252_;
v___y_1189_ = v___y_1253_;
v___y_1190_ = v___y_1254_;
v___y_1191_ = v___y_1255_;
v___y_1192_ = v___y_1256_;
v___y_1193_ = v___y_1257_;
goto v___jp_1181_;
}
case 1:
{
lean_object* v___x_1261_; uint8_t v_tag_1262_; 
lean_dec_ref(v_toGoalState_1245_);
lean_dec_ref(v_goal_1244_);
v___x_1261_ = lean_box(0);
v_tag_1262_ = 0;
struct lean_results_1 _res = {v___x_1261_, v_tag_1262_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1265_; 
lean_dec_ref(v_toGoalState_1245_);
lean_dec_ref(v_goal_1244_);
v_tag_1265_ = 1;
struct lean_results_1 _res = {v___y_1259_, v_tag_1265_};
return _res;
}
}
v_resetjp_1268_:
{
lean_object* v___y_1271_; uint8_t v___y_1272_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(v_mvarId_1267_, v_a_1169_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
lean_object* v___x_1274_; 
lean_inc(v___y_1271_);
lean_inc_ref(v_toGoalState_1266_);
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 1, v___y_1271_);
v___x_1274_ = v___x_1269_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_toGoalState_1266_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v___y_1271_);
v___x_1274_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
switch(lean_obj_tag(v_reason_1168_))
{
case 2:
{
goto v___jp_1275_;
}
case 3:
{
goto v___jp_1275_;
}
default: 
{
lean_dec(v___y_1271_);
lean_dec_ref(v_toGoalState_1266_);
lean_dec_ref(v_scope_1166_);
v_goal_1182_ = v___x_1274_;
v___y_1183_ = v_a_1169_;
v___y_1184_ = v_a_1170_;
v___y_1185_ = v_a_1171_;
v___y_1186_ = v_a_1172_;
v___y_1187_ = v_a_1173_;
v___y_1188_ = v_a_1174_;
v___y_1189_ = v_a_1175_;
v___y_1190_ = v_a_1176_;
v___y_1191_ = v_a_1177_;
v___y_1192_ = v_a_1178_;
v___y_1193_ = v_a_1179_;
goto v___jp_1181_;
}
}
v___jp_1275_:
{
lean_object* v___y_1276_; uint8_t v___y_1277_; 
lean_inc(v___y_1271_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_1271_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
lean_object* v___y_1278_; uint8_t v___y_1279_; 
lean_inc(v___y_1276_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___y_1276_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
if (v___y_1279_ == 0)
{
size_t v___x_1280_; size_t v___x_1281_; uint8_t v___x_1282_; 
v___x_1280_ = lean_ptr_addr(v___y_1276_);
lean_dec(v___y_1276_);
v___x_1281_ = lean_ptr_addr(v___y_1278_);
v___x_1282_ = lean_usize_dec_eq(v___x_1280_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___y_1283_; uint8_t v___y_1284_; 
lean_dec_ref(v___x_1274_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEqFast(v___y_1271_, v___y_1278_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_);
v___y_1283_ = _res.v0;
v___y_1284_ = _res.v1;
}
if (v___y_1284_ == 0)
{
lean_object* v___x_1285_; 
lean_inc(v___y_1283_);
lean_inc_ref(v_toGoalState_1266_);
v___x_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1285_, 0, v_toGoalState_1266_);
lean_ctor_set(v___x_1285_, 1, v___y_1283_);
v_goal_1244_ = v___x_1285_;
v_toGoalState_1245_ = v_toGoalState_1266_;
v_mvarId_1246_ = v___y_1283_;
v___y_1247_ = v_a_1169_;
v___y_1248_ = v_a_1170_;
v___y_1249_ = v_a_1171_;
v___y_1250_ = v_a_1172_;
v___y_1251_ = v_a_1173_;
v___y_1252_ = v_a_1174_;
v___y_1253_ = v_a_1175_;
v___y_1254_ = v_a_1176_;
v___y_1255_ = v_a_1177_;
v___y_1256_ = v_a_1178_;
v___y_1257_ = v_a_1179_;
goto v___jp_1243_;
}
else
{
uint8_t v_tag_1286_; 
lean_dec_ref(v_toGoalState_1266_);
lean_dec_ref(v_scope_1166_);
v_tag_1286_ = 1;
struct lean_results_1 _res = {v___y_1283_, v_tag_1286_};
return _res;
}
}
else
{
lean_dec(v___y_1278_);
v_goal_1244_ = v___x_1274_;
v_toGoalState_1245_ = v_toGoalState_1266_;
v_mvarId_1246_ = v___y_1271_;
v___y_1247_ = v_a_1169_;
v___y_1248_ = v_a_1170_;
v___y_1249_ = v_a_1171_;
v___y_1250_ = v_a_1172_;
v___y_1251_ = v_a_1173_;
v___y_1252_ = v_a_1174_;
v___y_1253_ = v_a_1175_;
v___y_1254_ = v_a_1176_;
v___y_1255_ = v_a_1177_;
v___y_1256_ = v_a_1178_;
v___y_1257_ = v_a_1179_;
goto v___jp_1243_;
}
}
else
{
uint8_t v_tag_1287_; 
lean_dec(v___y_1276_);
lean_dec_ref(v___x_1274_);
lean_dec(v___y_1271_);
lean_dec_ref(v_toGoalState_1266_);
lean_dec_ref(v_scope_1166_);
v_tag_1287_ = 1;
struct lean_results_1 _res = {v___y_1278_, v_tag_1287_};
return _res;
}
}
else
{
uint8_t v_tag_1288_; 
lean_dec_ref(v___x_1274_);
lean_dec(v___y_1271_);
lean_dec_ref(v_toGoalState_1266_);
lean_dec_ref(v_scope_1166_);
v_tag_1288_ = 1;
struct lean_results_1 _res = {v___y_1276_, v_tag_1288_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1290_; 
lean_del_object(v___x_1269_);
lean_dec_ref(v_toGoalState_1266_);
lean_dec_ref(v_scope_1166_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1290_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_emitVC___boxed(lean_object* v_scope_1292_, lean_object* v_goal_1293_, lean_object* v_reason_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v_res_1307_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_emitVC(v_scope_1292_, v_goal_1293_, v_reason_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_);
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
lean_dec(v_a_1305_);
lean_dec_ref(v_a_1304_);
lean_dec(v_a_1303_);
lean_dec_ref(v_a_1302_);
lean_dec(v_a_1301_);
lean_dec_ref(v_a_1300_);
lean_dec(v_a_1299_);
lean_dec_ref(v_a_1298_);
lean_dec(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_reason_1294_);
return v_res_1307_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_1308_, lean_object* v_k_1309_, uint8_t v_miss_1310_, size_t v_i_1311_){
_start:
{
size_t v___x_1312_; uint8_t v___x_1313_; 
v___x_1312_ = lean_array_size(v_keys_1308_);
v___x_1313_ = lean_usize_dec_lt(v_i_1311_, v___x_1312_);
if (v___x_1313_ == 0)
{
return v_miss_1310_;
}
else
{
lean_object* v_key_1314_; uint8_t v___x_1315_; 
v_key_1314_ = lean_array_uget_borrowed(v_keys_1308_, v_i_1311_);
v___x_1315_ = l_Lean_instBEqMVarId_beq(v_k_1309_, v_key_1314_);
if (v___x_1315_ == 0)
{
size_t v___x_1316_; size_t v___x_1317_; 
v___x_1316_ = ((size_t)1ULL);
v___x_1317_ = lean_usize_add(v_i_1311_, v___x_1316_);
v_i_1311_ = v___x_1317_;
goto _start;
}
else
{
return v___x_1315_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_1319_, lean_object* v_k_1320_, lean_object* v_miss_1321_, lean_object* v_i_1322_){
_start:
{
uint8_t v_miss_boxed_1323_; size_t v_i_boxed_1324_; uint8_t v_res_1325_; lean_object* v_r_1326_; 
v_miss_boxed_1323_ = lean_unbox(v_miss_1321_);
v_i_boxed_1324_ = lean_unbox_usize(v_i_1322_);
lean_dec(v_i_1322_);
v_res_1325_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_1319_, v_k_1320_, v_miss_boxed_1323_, v_i_boxed_1324_);
lean_dec(v_k_1320_);
lean_dec_ref(v_keys_1319_);
v_r_1326_ = lean_box(v_res_1325_);
return v_r_1326_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1327_, size_t v_x_1328_, lean_object* v_x_1329_){
_start:
{
if (lean_ptr_tag(v_x_1327_) == 0)
{
lean_object* v_es_1330_; lean_object* v___x_1331_; size_t v___x_1332_; size_t v___x_1333_; lean_object* v_j_1334_; lean_object* v___x_1335_; 
v_es_1330_ = lean_ctor_get(v_x_1327_, 0);
v___x_1331_ = lean_box(2);
v___x_1332_ = ((size_t)31ULL);
v___x_1333_ = lean_usize_land(v_x_1328_, v___x_1332_);
v_j_1334_ = lean_usize_to_nat(v___x_1333_);
v___x_1335_ = lean_array_get_borrowed(v___x_1331_, v_es_1330_, v_j_1334_);
lean_dec(v_j_1334_);
switch(lean_obj_tag(v___x_1335_))
{
case 0:
{
lean_object* v_key_1336_; uint8_t v___x_1337_; 
v_key_1336_ = lean_ctor_get(v___x_1335_, 0);
v___x_1337_ = l_Lean_instBEqMVarId_beq(v_x_1329_, v_key_1336_);
return v___x_1337_;
}
case 1:
{
lean_object* v_node_1338_; size_t v___x_1339_; size_t v___x_1340_; 
v_node_1338_ = lean_ctor_get(v___x_1335_, 0);
v___x_1339_ = ((size_t)5ULL);
v___x_1340_ = lean_usize_shift_right(v_x_1328_, v___x_1339_);
v_x_1327_ = v_node_1338_;
v_x_1328_ = v___x_1340_;
goto _start;
}
case 2:
{
uint8_t v___x_1342_; 
v___x_1342_ = 0;
return v___x_1342_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1343_; uint8_t v___x_1344_; size_t v_i_1345_; uint8_t v___x_1346_; 
v_ks_1343_ = lean_ctor_get(v_x_1327_, 0);
v___x_1344_ = 0;
v_i_1345_ = ((size_t)0ULL);
v___x_1346_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_1343_, v_x_1329_, v___x_1344_, v_i_1345_);
return v___x_1346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1347_, lean_object* v_x_1348_, lean_object* v_x_1349_){
_start:
{
size_t v_x_18017__boxed_1350_; uint8_t v_res_1351_; lean_object* v_r_1352_; 
v_x_18017__boxed_1350_ = lean_unbox_usize(v_x_1348_);
lean_dec(v_x_1348_);
v_res_1351_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(v_x_1347_, v_x_18017__boxed_1350_, v_x_1349_);
lean_dec(v_x_1349_);
lean_dec_ref(v_x_1347_);
v_r_1352_ = lean_box(v_res_1351_);
return v_r_1352_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(lean_object* v_x_1353_, lean_object* v_x_1354_){
_start:
{
uint64_t v___x_1355_; size_t v___x_1356_; uint8_t v___x_1357_; 
v___x_1355_ = l_Lean_instHashableMVarId_hash(v_x_1354_);
v___x_1356_ = lean_uint64_to_usize(v___x_1355_);
v___x_1357_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(v_x_1353_, v___x_1356_, v_x_1354_);
return v___x_1357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg___boxed(lean_object* v_x_1358_, lean_object* v_x_1359_){
_start:
{
uint8_t v_res_1360_; lean_object* v_r_1361_; 
v_res_1360_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_x_1358_, v_x_1359_);
lean_dec(v_x_1359_);
lean_dec_ref(v_x_1358_);
v_r_1361_ = lean_box(v_res_1360_);
return v_r_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(lean_object* v_mvarId_1362_, lean_object* v___y_1363_){
_start:
{
lean_object* v___x_1365_; lean_object* v_mctx_1366_; lean_object* v_eAssignment_1367_; uint8_t v___x_1368_; uint8_t v_tag_1369_; lean_object* v___x_1370_; 
v___x_1365_ = lean_st_ref_get(v___y_1363_);
v_mctx_1366_ = lean_ctor_get(v___x_1365_, 0);
lean_inc_ref(v_mctx_1366_);
lean_dec(v___x_1365_);
v_eAssignment_1367_ = lean_ctor_get(v_mctx_1366_, 8);
lean_inc_ref(v_eAssignment_1367_);
lean_dec_ref(v_mctx_1366_);
v___x_1368_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_eAssignment_1367_, v_mvarId_1362_);
lean_dec_ref(v_eAssignment_1367_);
v_tag_1369_ = 0;
v___x_1370_ = lean_box(v___x_1368_);
struct lean_results_1 _res = {v___x_1370_, v_tag_1369_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg___boxed(lean_object* v_mvarId_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(v_mvarId_1371_, v___y_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v___y_1372_);
lean_dec(v_mvarId_1371_);
return v_res_1374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(lean_object* v___x_1375_, lean_object* v_scope_1376_, size_t v_sz_1377_, size_t v_i_1378_, lean_object* v_bs_1379_){
_start:
{
uint8_t v___x_1380_; 
v___x_1380_ = lean_usize_dec_lt(v_i_1378_, v_sz_1377_);
if (v___x_1380_ == 0)
{
lean_dec_ref(v_scope_1376_);
lean_dec_ref(v___x_1375_);
return v_bs_1379_;
}
else
{
lean_object* v_v_1381_; lean_object* v___x_1382_; lean_object* v_bs_x27_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; size_t v___x_1386_; size_t v___x_1387_; lean_object* v___x_1388_; 
v_v_1381_ = lean_array_uget(v_bs_1379_, v_i_1378_);
v___x_1382_ = lean_unsigned_to_nat(0u);
v_bs_x27_1383_ = lean_array_uset(v_bs_1379_, v_i_1378_, v___x_1382_);
lean_inc_ref(v___x_1375_);
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1375_);
lean_ctor_set(v___x_1384_, 1, v_v_1381_);
lean_inc_ref(v_scope_1376_);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
lean_ctor_set(v___x_1385_, 1, v_scope_1376_);
v___x_1386_ = ((size_t)1ULL);
v___x_1387_ = lean_usize_add(v_i_1378_, v___x_1386_);
v___x_1388_ = lean_array_uset(v_bs_x27_1383_, v_i_1378_, v___x_1385_);
v_i_1378_ = v___x_1387_;
v_bs_1379_ = v___x_1388_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1___boxed(lean_object* v___x_1390_, lean_object* v_scope_1391_, lean_object* v_sz_1392_, lean_object* v_i_1393_, lean_object* v_bs_1394_){
_start:
{
size_t v_sz_boxed_1395_; size_t v_i_boxed_1396_; lean_object* v_res_1397_; 
v_sz_boxed_1395_ = lean_unbox_usize(v_sz_1392_);
lean_dec(v_sz_1392_);
v_i_boxed_1396_ = lean_unbox_usize(v_i_1393_);
lean_dec(v_i_1393_);
v_res_1397_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(v___x_1390_, v_scope_1391_, v_sz_boxed_1395_, v_i_boxed_1396_, v_bs_1394_);
return v_res_1397_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(lean_object* v_a_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v___x_1411_ = lean_array_get_size(v_a_1398_);
v___x_1412_ = lean_unsigned_to_nat(1u);
v___x_1413_ = lean_nat_sub(v___x_1411_, v___x_1412_);
v___x_1414_ = lean_nat_dec_lt(v___x_1413_, v___x_1411_);
if (v___x_1414_ == 0)
{
uint8_t v_tag_1415_; 
lean_dec(v___x_1413_);
v_tag_1415_ = 0;
struct lean_results_1 _res = {v_a_1398_, v_tag_1415_};
return _res;
}
else
{
lean_object* v___x_1416_; lean_object* v_goal_1417_; lean_object* v_scope_1418_; lean_object* v_toGoalState_1419_; lean_object* v_mvarId_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1466_; 
v___x_1416_ = lean_array_fget_borrowed(v_a_1398_, v___x_1413_);
lean_dec(v___x_1413_);
v_goal_1417_ = lean_ctor_get(v___x_1416_, 0);
lean_inc_ref(v_goal_1417_);
v_scope_1418_ = lean_ctor_get(v___x_1416_, 1);
lean_inc_ref(v_scope_1418_);
v_toGoalState_1419_ = lean_ctor_get(v_goal_1417_, 0);
v_mvarId_1420_ = lean_ctor_get(v_goal_1417_, 1);
v_isSharedCheck_1466_ = !lean_is_exclusive(v_goal_1417_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1422_ = v_goal_1417_;
v_isShared_1423_ = v_isSharedCheck_1466_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_mvarId_1420_);
lean_inc(v_toGoalState_1419_);
lean_dec(v_goal_1417_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1466_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1424_; lean_object* v___y_1425_; uint8_t v___y_1426_; 
v___x_1424_ = lean_array_pop(v_a_1398_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(v_mvarId_1420_, v___y_1407_);
v___y_1425_ = _res.v0;
v___y_1426_ = _res.v1;
}
if (v___y_1426_ == 0)
{
uint8_t v___x_1427_; 
v___x_1427_ = lean_unbox(v___y_1425_);
lean_dec(v___y_1425_);
if (v___x_1427_ == 0)
{
lean_object* v___y_1428_; uint8_t v___y_1429_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_finalizeJoinPoint(v_mvarId_1420_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
lean_object* v___x_1431_; 
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 1, v___y_1428_);
v___x_1431_ = v___x_1422_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v_toGoalState_1419_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v___y_1428_);
v___x_1431_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
lean_object* v___y_1432_; uint8_t v___y_1433_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(v___x_1431_, v___y_1399_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v___y_1432_ = _res.v0;
v___y_1433_ = _res.v1;
}
if (v___y_1433_ == 0)
{
lean_object* v_toGoalState_1434_; uint8_t v_inconsistent_1435_; 
v_toGoalState_1434_ = lean_ctor_get(v___y_1432_, 0);
v_inconsistent_1435_ = lean_ctor_get_uint8(v_toGoalState_1434_, sizeof(void*)*22 + 8);
if (v_inconsistent_1435_ == 0)
{
lean_object* v_mvarId_1436_; lean_object* v___y_1437_; uint8_t v___y_1438_; 
v_mvarId_1436_ = lean_ctor_get(v___y_1432_, 1);
lean_inc(v_mvarId_1436_);
lean_inc_ref(v_scope_1418_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_solve(v_scope_1418_, v_mvarId_1436_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
if (v___y_1438_ == 0)
{
if (lean_obj_tag(v___y_1437_) == 0)
{
lean_object* v_scope_1439_; lean_object* v_subgoals_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
lean_inc_ref(v_toGoalState_1434_);
lean_dec(v___y_1432_);
lean_dec_ref(v_scope_1418_);
v_scope_1439_ = lean_ctor_get(v___y_1437_, 0);
lean_inc_ref(v_scope_1439_);
v_subgoals_1440_ = lean_ctor_get(v___y_1437_, 1);
lean_inc(v_subgoals_1440_);
lean_dec_ref_known(v___y_1437_, 2);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(v_subgoals_1440_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
lean_dec(v_subgoals_1440_);
if (v___y_1442_ == 0)
{
lean_object* v___x_1443_; size_t v_sz_1444_; size_t v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1443_ = l_Array_reverse___redArg(v___y_1441_);
v_sz_1444_ = lean_array_size(v___x_1443_);
v___x_1445_ = ((size_t)0ULL);
v___x_1446_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(v_toGoalState_1434_, v_scope_1439_, v_sz_1444_, v___x_1445_, v___x_1443_);
v___x_1447_ = l_Array_append___redArg(v___x_1424_, v___x_1446_);
lean_dec_ref(v___x_1446_);
v_a_1398_ = v___x_1447_;
goto _start;
}
else
{
uint8_t v_tag_1450_; 
lean_dec_ref(v_scope_1439_);
lean_dec_ref(v_toGoalState_1434_);
lean_dec_ref(v___x_1424_);
v_tag_1450_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1450_};
return _res;
}
}
else
{
lean_object* v_reason_1451_; lean_object* v___y_1452_; uint8_t v___y_1453_; 
v_reason_1451_ = lean_ctor_get(v___y_1437_, 0);
lean_inc(v_reason_1451_);
lean_dec_ref_known(v___y_1437_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_emitVC(v_scope_1418_, v___y_1432_, v_reason_1451_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
lean_dec(v_reason_1451_);
if (v___y_1453_ == 0)
{
lean_dec(v___y_1452_);
v_a_1398_ = v___x_1424_;
goto _start;
}
else
{
uint8_t v_tag_1456_; 
lean_dec_ref(v___x_1424_);
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1456_};
return _res;
}
}
}
else
{
uint8_t v_tag_1457_; 
lean_dec(v___y_1432_);
lean_dec_ref(v___x_1424_);
lean_dec_ref(v_scope_1418_);
v_tag_1457_ = 1;
struct lean_results_1 _res = {v___y_1437_, v_tag_1457_};
return _res;
}
}
else
{
lean_dec(v___y_1432_);
lean_dec_ref(v_scope_1418_);
v_a_1398_ = v___x_1424_;
goto _start;
}
}
else
{
uint8_t v_tag_1460_; 
lean_dec_ref(v___x_1424_);
lean_dec_ref(v_scope_1418_);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v___y_1432_, v_tag_1460_};
return _res;
}
}
}
else
{
uint8_t v_tag_1462_; 
lean_dec_ref(v___x_1424_);
lean_del_object(v___x_1422_);
lean_dec_ref(v_toGoalState_1419_);
lean_dec_ref(v_scope_1418_);
v_tag_1462_ = 1;
struct lean_results_1 _res = {v___y_1428_, v_tag_1462_};
return _res;
}
}
else
{
lean_del_object(v___x_1422_);
lean_dec(v_mvarId_1420_);
lean_dec_ref(v_toGoalState_1419_);
lean_dec_ref(v_scope_1418_);
v_a_1398_ = v___x_1424_;
goto _start;
}
}
else
{
uint8_t v_tag_1465_; 
lean_dec_ref(v___x_1424_);
lean_del_object(v___x_1422_);
lean_dec(v_mvarId_1420_);
lean_dec_ref(v_toGoalState_1419_);
lean_dec_ref(v_scope_1418_);
v_tag_1465_ = 1;
struct lean_results_1 _res = {v___y_1425_, v_tag_1465_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg___boxed(lean_object* v_a_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
lean_object* v_res_1480_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(v_a_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
v_res_1480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1480_, 0, _res.v0);
}
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
return v_res_1480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_work(lean_object* v_scope_1481_, lean_object* v_goal_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v_toGoalState_1495_; lean_object* v_mvarId_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1515_; 
v_toGoalState_1495_ = lean_ctor_get(v_goal_1482_, 0);
v_mvarId_1496_ = lean_ctor_get(v_goal_1482_, 1);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_goal_1482_);
if (v_isSharedCheck_1515_ == 0)
{
v___x_1498_ = v_goal_1482_;
v_isShared_1499_ = v_isSharedCheck_1515_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_mvarId_1496_);
lean_inc(v_toGoalState_1495_);
lean_dec(v_goal_1482_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1515_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___y_1500_; uint8_t v___y_1501_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_mvarId_1496_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
lean_object* v___x_1503_; 
if (v_isShared_1499_ == 0)
{
lean_ctor_set(v___x_1498_, 1, v___y_1500_);
v___x_1503_ = v___x_1498_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v_toGoalState_1495_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v___y_1500_);
v___x_1503_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
v___x_1504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1503_);
lean_ctor_set(v___x_1504_, 1, v_scope_1481_);
v___x_1505_ = lean_unsigned_to_nat(1u);
v___x_1506_ = lean_mk_empty_array_with_capacity(v___x_1505_);
v___x_1507_ = lean_array_push(v___x_1506_, v___x_1504_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(v___x_1507_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
lean_object* v___x_1510_; uint8_t v_tag_1511_; 
lean_dec(v___y_1508_);
v___x_1510_ = lean_box(0);
v_tag_1511_ = 0;
struct lean_results_1 _res = {v___x_1510_, v_tag_1511_};
return _res;
}
else
{
uint8_t v_tag_1512_; 
v_tag_1512_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1512_};
return _res;
}
}
}
else
{
uint8_t v_tag_1514_; 
lean_del_object(v___x_1498_);
lean_dec_ref(v_toGoalState_1495_);
lean_dec_ref(v_scope_1481_);
v_tag_1514_ = 1;
struct lean_results_1 _res = {v___y_1500_, v_tag_1514_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_work___boxed(lean_object* v_scope_1516_, lean_object* v_goal_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_){
_start:
{
lean_object* v_res_1530_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_work(v_scope_1516_, v_goal_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
v_res_1530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1530_, 0, _res.v0);
}
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
lean_dec(v_a_1526_);
lean_dec_ref(v_a_1525_);
lean_dec(v_a_1524_);
lean_dec_ref(v_a_1523_);
lean_dec(v_a_1522_);
lean_dec_ref(v_a_1521_);
lean_dec(v_a_1520_);
lean_dec(v_a_1519_);
lean_dec_ref(v_a_1518_);
return v_res_1530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0(lean_object* v_mvarId_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(v_mvarId_1531_, v___y_1540_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___boxed(lean_object* v_mvarId_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_){
_start:
{
lean_object* v_res_1559_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0(v_mvarId_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_);
v_res_1559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1559_, 0, _res.v0);
}
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v_mvarId_1546_);
return v_res_1559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2(lean_object* v_inst_1560_, lean_object* v_a_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(v_a_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___boxed(lean_object* v_inst_1576_, lean_object* v_a_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2(v_inst_1576_, v_a_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
lean_dec(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
return v_res_1590_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0(lean_object* v_00_u03b2_1591_, lean_object* v_x_1592_, lean_object* v_x_1593_){
_start:
{
uint8_t v___x_1594_; 
v___x_1594_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_x_1592_, v_x_1593_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1595_, lean_object* v_x_1596_, lean_object* v_x_1597_){
_start:
{
uint8_t v_res_1598_; lean_object* v_r_1599_; 
v_res_1598_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0(v_00_u03b2_1595_, v_x_1596_, v_x_1597_);
lean_dec(v_x_1597_);
lean_dec_ref(v_x_1596_);
v_r_1599_ = lean_box(v_res_1598_);
return v_r_1599_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1600_, lean_object* v_x_1601_, size_t v_x_1602_, lean_object* v_x_1603_){
_start:
{
uint8_t v___x_1604_; 
v___x_1604_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(v_x_1601_, v_x_1602_, v_x_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1605_, lean_object* v_x_1606_, lean_object* v_x_1607_, lean_object* v_x_1608_){
_start:
{
size_t v_x_18409__boxed_1609_; uint8_t v_res_1610_; lean_object* v_r_1611_; 
v_x_18409__boxed_1609_ = lean_unbox_usize(v_x_1607_);
lean_dec(v_x_1607_);
v_res_1610_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1(v_00_u03b2_1605_, v_x_1606_, v_x_18409__boxed_1609_, v_x_1608_);
lean_dec(v_x_1608_);
lean_dec_ref(v_x_1606_);
v_r_1611_ = lean_box(v_res_1610_);
return v_r_1611_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_1612_, lean_object* v_keys_1613_, lean_object* v_vals_1614_, lean_object* v_heq_1615_, lean_object* v_k_1616_, uint8_t v_miss_1617_, size_t v_i_1618_){
_start:
{
uint8_t v___x_1619_; 
v___x_1619_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_1613_, v_k_1616_, v_miss_1617_, v_i_1618_);
return v___x_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1620_, lean_object* v_keys_1621_, lean_object* v_vals_1622_, lean_object* v_heq_1623_, lean_object* v_k_1624_, lean_object* v_miss_1625_, lean_object* v_i_1626_){
_start:
{
uint8_t v_miss_boxed_1627_; size_t v_i_boxed_1628_; uint8_t v_res_1629_; lean_object* v_r_1630_; 
v_miss_boxed_1627_ = lean_unbox(v_miss_1625_);
v_i_boxed_1628_ = lean_unbox_usize(v_i_1626_);
lean_dec(v_i_1626_);
v_res_1629_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_1620_, v_keys_1621_, v_vals_1622_, v_heq_1623_, v_k_1624_, v_miss_boxed_1627_, v_i_boxed_1628_);
lean_dec(v_k_1624_);
lean_dec_ref(v_vals_1622_);
lean_dec_ref(v_keys_1621_);
v_r_1630_ = lean_box(v_res_1629_);
return v_r_1630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(lean_object* v_x_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v_config_1642_; lean_object* v_sharedExprs_1643_; uint8_t v_verbose_1644_; uint8_t v_enforceUnfoldReducible_1645_; uint8_t v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v_config_1642_ = lean_ctor_get(v___y_1635_, 1);
v_sharedExprs_1643_ = lean_ctor_get(v___y_1635_, 0);
v_verbose_1644_ = lean_ctor_get_uint8(v_config_1642_, 0);
v_enforceUnfoldReducible_1645_ = lean_ctor_get_uint8(v_config_1642_, 1);
v___x_1646_ = 0;
v___x_1647_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_1647_, 0, v_verbose_1644_);
lean_ctor_set_uint8(v___x_1647_, 1, v_enforceUnfoldReducible_1645_);
lean_ctor_set_uint8(v___x_1647_, 2, v___x_1646_);
lean_inc_ref(v_sharedExprs_1643_);
v___x_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1648_, 0, v_sharedExprs_1643_);
lean_ctor_set(v___x_1648_, 1, v___x_1647_);
lean_inc(v___y_1640_);
lean_inc_ref(v___y_1639_);
lean_inc(v___y_1638_);
lean_inc_ref(v___y_1637_);
lean_inc(v___y_1636_);
lean_inc(v___y_1634_);
lean_inc_ref(v___y_1633_);
lean_inc(v___y_1632_);
v___x_1649_ = lean_apply_10(v_x_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___x_1648_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1649_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1649_);
lean_dec_ref(v___x_1649_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg___boxed(lean_object* v_x_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_){
_start:
{
lean_object* v_res_1661_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(v_x_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_);
v_res_1661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1661_, 0, _res.v0);
}
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec_ref(v___y_1656_);
lean_dec(v___y_1655_);
lean_dec_ref(v___y_1654_);
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v___y_1651_);
return v_res_1661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1(lean_object* v_00_u03b1_1662_, lean_object* v_x_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
return l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(v_x_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___boxed(lean_object* v_00_u03b1_1676_, lean_object* v_x_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
lean_object* v_res_1688_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1(v_00_u03b1_1676_, v_x_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_);
v_res_1688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1688_, 0, _res.v0);
}
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec(v___y_1678_);
return v_res_1688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_run___lam__0(lean_object* v_initState_1689_, lean_object* v_scope_1690_, lean_object* v_goal_1691_, lean_object* v_ctx_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
lean_object* v___x_1703_; lean_object* v___y_1704_; uint8_t v___y_1705_; 
v___x_1703_ = lean_st_mk_ref(v_initState_1689_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_work(v_scope_1690_, v_goal_1691_, v_ctx_1692_, v___x_1703_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
v___y_1704_ = _res.v0;
v___y_1705_ = _res.v1;
}
if (v___y_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v___x_1707_; uint8_t v_tag_1708_; 
v___x_1706_ = lean_st_ref_get(v___x_1703_);
lean_dec(v___x_1703_);
v___x_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___y_1704_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v_tag_1708_ = 0;
struct lean_results_1 _res = {v___x_1707_, v_tag_1708_};
return _res;
}
else
{
uint8_t v_tag_1709_; 
lean_dec(v___x_1703_);
v_tag_1709_ = 1;
struct lean_results_1 _res = {v___y_1704_, v_tag_1709_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___lam__0___boxed(lean_object* v_initState_1710_, lean_object* v_scope_1711_, lean_object* v_goal_1712_, lean_object* v_ctx_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_){
_start:
{
lean_object* v_res_1724_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_run___lam__0(v_initState_1710_, v_scope_1711_, v_goal_1712_, v_ctx_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
v_res_1724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1724_, 0, _res.v0);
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
lean_dec_ref(v_ctx_1713_);
return v_res_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(lean_object* v_mvarId_1725_, lean_object* v___y_1726_){
_start:
{
lean_object* v___x_1728_; lean_object* v_mctx_1729_; lean_object* v_eAssignment_1730_; uint8_t v___x_1731_; uint8_t v_tag_1732_; lean_object* v___x_1733_; 
v___x_1728_ = lean_st_ref_get(v___y_1726_);
v_mctx_1729_ = lean_ctor_get(v___x_1728_, 0);
lean_inc_ref(v_mctx_1729_);
lean_dec(v___x_1728_);
v_eAssignment_1730_ = lean_ctor_get(v_mctx_1729_, 8);
lean_inc_ref(v_eAssignment_1730_);
lean_dec_ref(v_mctx_1729_);
v___x_1731_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_eAssignment_1730_, v_mvarId_1725_);
lean_dec_ref(v_eAssignment_1730_);
v_tag_1732_ = 0;
v___x_1733_ = lean_box(v___x_1731_);
struct lean_results_1 _res = {v___x_1733_, v_tag_1732_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg___boxed(lean_object* v_mvarId_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v_res_1737_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(v_mvarId_1734_, v___y_1735_);
v_res_1737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1737_, 0, _res.v0);
}
lean_dec(v___y_1735_);
lean_dec(v_mvarId_1734_);
return v_res_1737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(lean_object* v_as_1738_, size_t v_i_1739_, size_t v_stop_1740_, lean_object* v_b_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
lean_object* v_a_1753_; uint8_t v___x_1758_; 
v___x_1758_ = lean_usize_dec_eq(v_i_1739_, v_stop_1740_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; lean_object* v_mvarId_1760_; lean_object* v___y_1761_; uint8_t v___y_1762_; 
v___x_1759_ = lean_array_uget_borrowed(v_as_1738_, v_i_1739_);
v_mvarId_1760_ = lean_ctor_get(v___x_1759_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(v_mvarId_1760_, v___y_1748_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
if (v___y_1762_ == 0)
{
uint8_t v___x_1763_; 
v___x_1763_ = lean_unbox(v___y_1761_);
lean_dec(v___y_1761_);
if (v___x_1763_ == 0)
{
lean_object* v___x_1764_; 
lean_inc(v___x_1759_);
v___x_1764_ = lean_array_push(v_b_1741_, v___x_1759_);
v_a_1753_ = v___x_1764_;
goto v___jp_1752_;
}
else
{
v_a_1753_ = v_b_1741_;
goto v___jp_1752_;
}
}
else
{
uint8_t v_tag_1765_; 
lean_dec_ref(v_b_1741_);
v_tag_1765_ = 1;
struct lean_results_1 _res = {v___y_1761_, v_tag_1765_};
return _res;
}
}
else
{
uint8_t v_tag_1766_; 
v_tag_1766_ = 0;
struct lean_results_1 _res = {v_b_1741_, v_tag_1766_};
return _res;
}
v___jp_1752_:
{
size_t v___x_1754_; size_t v___x_1755_; 
v___x_1754_ = ((size_t)1ULL);
v___x_1755_ = lean_usize_add(v_i_1739_, v___x_1754_);
v_i_1739_ = v___x_1755_;
v_b_1741_ = v_a_1753_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5___boxed(lean_object* v_as_1767_, lean_object* v_i_1768_, lean_object* v_stop_1769_, lean_object* v_b_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
size_t v_i_boxed_1781_; size_t v_stop_boxed_1782_; lean_object* v_res_1783_; 
v_i_boxed_1781_ = lean_unbox_usize(v_i_1768_);
lean_dec(v_i_1768_);
v_stop_boxed_1782_ = lean_unbox_usize(v_stop_1769_);
lean_dec(v_stop_1769_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(v_as_1767_, v_i_boxed_1781_, v_stop_boxed_1782_, v_b_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_);
v_res_1783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1783_, 0, _res.v0);
}
lean_dec(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v_as_1767_);
return v_res_1783_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(size_t v_sz_1785_, size_t v_i_1786_, lean_object* v_bs_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
uint8_t v___x_1793_; 
v___x_1793_ = lean_usize_dec_lt(v_i_1786_, v_sz_1785_);
if (v___x_1793_ == 0)
{
uint8_t v_tag_1794_; 
v_tag_1794_ = 0;
struct lean_results_1 _res = {v_bs_1787_, v_tag_1794_};
return _res;
}
else
{
lean_object* v_v_1795_; lean_object* v_mvarId_1796_; lean_object* v___x_1797_; lean_object* v_bs_x27_1798_; lean_object* v___x_1799_; lean_object* v___y_1800_; uint8_t v___y_1801_; 
v_v_1795_ = lean_array_uget_borrowed(v_bs_1787_, v_i_1786_);
v_mvarId_1796_ = lean_ctor_get(v_v_1795_, 1);
lean_inc_n(v_mvarId_1796_, 2);
v___x_1797_ = lean_unsigned_to_nat(0u);
v_bs_x27_1798_ = lean_array_uset(v_bs_1787_, v_i_1786_, v___x_1797_);
v___x_1799_ = lean_usize_to_nat(v_i_1786_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1796_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
if (v___y_1801_ == 0)
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; 
v___x_1802_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0));
v___x_1803_ = lean_unsigned_to_nat(1u);
v___x_1804_ = lean_nat_add(v___x_1799_, v___x_1803_);
lean_dec(v___x_1799_);
v___x_1805_ = l_Nat_reprFast(v___x_1804_);
lean_dec(v___x_1804_);
v___x_1806_ = lean_string_append(v___x_1802_, v___x_1805_);
lean_dec_ref(v___x_1805_);
v___x_1807_ = lean_box(0);
v___x_1808_ = l_Lean_Name_str___override(v___x_1807_, v___x_1806_);
v___x_1809_ = l_Lean_Name_eraseMacroScopes(v___y_1800_);
lean_dec(v___y_1800_);
v___x_1810_ = l_Lean_Name_append(v___x_1808_, v___x_1809_);
{
struct lean_results_1 _res = l_Lean_MVarId_setTag___redArg(v_mvarId_1796_, v___x_1810_, v___y_1789_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
size_t v___x_1813_; size_t v___x_1814_; lean_object* v___x_1815_; 
v___x_1813_ = ((size_t)1ULL);
v___x_1814_ = lean_usize_add(v_i_1786_, v___x_1813_);
v___x_1815_ = lean_array_uset(v_bs_x27_1798_, v_i_1786_, v___y_1811_);
v_i_1786_ = v___x_1814_;
v_bs_1787_ = v___x_1815_;
goto _start;
}
else
{
uint8_t v_tag_1818_; 
lean_dec_ref(v_bs_x27_1798_);
v_tag_1818_ = 1;
struct lean_results_1 _res = {v___y_1811_, v_tag_1818_};
return _res;
}
}
else
{
uint8_t v_tag_1819_; 
lean_dec(v___x_1799_);
lean_dec_ref(v_bs_x27_1798_);
lean_dec(v_mvarId_1796_);
v_tag_1819_ = 1;
struct lean_results_1 _res = {v___y_1800_, v_tag_1819_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___boxed(lean_object* v_sz_1820_, lean_object* v_i_1821_, lean_object* v_bs_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
size_t v_sz_boxed_1828_; size_t v_i_boxed_1829_; lean_object* v_res_1830_; 
v_sz_boxed_1828_ = lean_unbox_usize(v_sz_1820_);
lean_dec(v_sz_1820_);
v_i_boxed_1829_ = lean_unbox_usize(v_i_1821_);
lean_dec(v_i_1821_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(v_sz_boxed_1828_, v_i_boxed_1829_, v_bs_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
v_res_1830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1830_, 0, _res.v0);
}
lean_dec(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
return v_res_1830_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(size_t v_sz_1832_, size_t v_i_1833_, lean_object* v_bs_1834_, lean_object* v___y_1835_){
_start:
{
uint8_t v___x_1837_; 
v___x_1837_ = lean_usize_dec_lt(v_i_1833_, v_sz_1832_);
if (v___x_1837_ == 0)
{
uint8_t v_tag_1838_; 
v_tag_1838_ = 0;
struct lean_results_1 _res = {v_bs_1834_, v_tag_1838_};
return _res;
}
else
{
lean_object* v_v_1839_; lean_object* v___x_1840_; lean_object* v_bs_x27_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___y_1850_; uint8_t v___y_1851_; 
v_v_1839_ = lean_array_uget(v_bs_1834_, v_i_1833_);
v___x_1840_ = lean_unsigned_to_nat(0u);
v_bs_x27_1841_ = lean_array_uset(v_bs_1834_, v_i_1833_, v___x_1840_);
v___x_1842_ = lean_usize_to_nat(v_i_1833_);
v___x_1843_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0));
v___x_1844_ = lean_unsigned_to_nat(1u);
v___x_1845_ = lean_nat_add(v___x_1842_, v___x_1844_);
lean_dec(v___x_1842_);
v___x_1846_ = l_Nat_reprFast(v___x_1845_);
lean_dec(v___x_1845_);
v___x_1847_ = lean_string_append(v___x_1843_, v___x_1846_);
lean_dec_ref(v___x_1846_);
v___x_1848_ = lean_box(0);
v___x_1849_ = l_Lean_Name_str___override(v___x_1848_, v___x_1847_);
{
struct lean_results_1 _res = l_Lean_MVarId_setTag___redArg(v_v_1839_, v___x_1849_, v___y_1835_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
size_t v___x_1852_; size_t v___x_1853_; lean_object* v___x_1854_; 
v___x_1852_ = ((size_t)1ULL);
v___x_1853_ = lean_usize_add(v_i_1833_, v___x_1852_);
v___x_1854_ = lean_array_uset(v_bs_x27_1841_, v_i_1833_, v___y_1850_);
v_i_1833_ = v___x_1853_;
v_bs_1834_ = v___x_1854_;
goto _start;
}
else
{
uint8_t v_tag_1857_; 
lean_dec_ref(v_bs_x27_1841_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1850_, v_tag_1857_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___boxed(lean_object* v_sz_1858_, lean_object* v_i_1859_, lean_object* v_bs_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_){
_start:
{
size_t v_sz_boxed_1863_; size_t v_i_boxed_1864_; lean_object* v_res_1865_; 
v_sz_boxed_1863_ = lean_unbox_usize(v_sz_1858_);
lean_dec(v_sz_1858_);
v_i_boxed_1864_ = lean_unbox_usize(v_i_1859_);
lean_dec(v_i_1859_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(v_sz_boxed_1863_, v_i_boxed_1864_, v_bs_1860_, v___y_1861_);
v_res_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1865_, 0, _res.v0);
}
lean_dec(v___y_1861_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(lean_object* v_as_1866_, size_t v_i_1867_, size_t v_stop_1868_, lean_object* v_b_1869_){
_start:
{
lean_object* v___y_1871_; uint8_t v___x_1875_; 
v___x_1875_ = lean_usize_dec_eq(v_i_1867_, v_stop_1868_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; uint8_t v_retired_1877_; 
v___x_1876_ = lean_array_uget_borrowed(v_as_1866_, v_i_1867_);
v_retired_1877_ = lean_ctor_get_uint8(v___x_1876_, sizeof(void*)*4);
if (v_retired_1877_ == 0)
{
lean_object* v_frameStx_1878_; lean_object* v___x_1879_; 
v_frameStx_1878_ = lean_ctor_get(v___x_1876_, 2);
lean_inc(v_frameStx_1878_);
v___x_1879_ = lean_array_push(v_b_1869_, v_frameStx_1878_);
v___y_1871_ = v___x_1879_;
goto v___jp_1870_;
}
else
{
v___y_1871_ = v_b_1869_;
goto v___jp_1870_;
}
}
else
{
return v_b_1869_;
}
v___jp_1870_:
{
size_t v___x_1872_; size_t v___x_1873_; 
v___x_1872_ = ((size_t)1ULL);
v___x_1873_ = lean_usize_add(v_i_1867_, v___x_1872_);
v_i_1867_ = v___x_1873_;
v_b_1869_ = v___y_1871_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2___boxed(lean_object* v_as_1880_, lean_object* v_i_1881_, lean_object* v_stop_1882_, lean_object* v_b_1883_){
_start:
{
size_t v_i_boxed_1884_; size_t v_stop_boxed_1885_; lean_object* v_res_1886_; 
v_i_boxed_1884_ = lean_unbox_usize(v_i_1881_);
lean_dec(v_i_1881_);
v_stop_boxed_1885_ = lean_unbox_usize(v_stop_1882_);
lean_dec(v_stop_1882_);
v_res_1886_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(v_as_1880_, v_i_boxed_1884_, v_stop_boxed_1885_, v_b_1883_);
lean_dec_ref(v_as_1880_);
return v_res_1886_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(lean_object* v_as_1887_, lean_object* v_start_1888_, lean_object* v_stop_1889_){
_start:
{
lean_object* v___x_1890_; uint8_t v___x_1891_; 
v___x_1890_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10));
v___x_1891_ = lean_nat_dec_lt(v_start_1888_, v_stop_1889_);
if (v___x_1891_ == 0)
{
return v___x_1890_;
}
else
{
lean_object* v___x_1892_; uint8_t v___x_1893_; 
v___x_1892_ = lean_array_get_size(v_as_1887_);
v___x_1893_ = lean_nat_dec_le(v_stop_1889_, v___x_1892_);
if (v___x_1893_ == 0)
{
uint8_t v___x_1894_; 
v___x_1894_ = lean_nat_dec_lt(v_start_1888_, v___x_1892_);
if (v___x_1894_ == 0)
{
return v___x_1890_;
}
else
{
size_t v___x_1895_; size_t v___x_1896_; lean_object* v___x_1897_; 
v___x_1895_ = lean_usize_of_nat(v_start_1888_);
v___x_1896_ = lean_usize_of_nat(v___x_1892_);
v___x_1897_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(v_as_1887_, v___x_1895_, v___x_1896_, v___x_1890_);
return v___x_1897_;
}
}
else
{
size_t v___x_1898_; size_t v___x_1899_; lean_object* v___x_1900_; 
v___x_1898_ = lean_usize_of_nat(v_start_1888_);
v___x_1899_ = lean_usize_of_nat(v_stop_1889_);
v___x_1900_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(v_as_1887_, v___x_1898_, v___x_1899_, v___x_1890_);
return v___x_1900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2___boxed(lean_object* v_as_1901_, lean_object* v_start_1902_, lean_object* v_stop_1903_){
_start:
{
lean_object* v_res_1904_; 
v_res_1904_ = l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(v_as_1901_, v_start_1902_, v_stop_1903_);
lean_dec(v_stop_1903_);
lean_dec(v_start_1902_);
lean_dec_ref(v_as_1901_);
return v_res_1904_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__0(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1905_ = lean_box(0);
v___x_1906_ = lean_unsigned_to_nat(16u);
v___x_1907_ = lean_mk_array(v___x_1906_, v___x_1905_);
return v___x_1907_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__1(void){
_start:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1908_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__0, &l_Lean_Elab_Tactic_VCGen_run___closed__0_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__0);
v___x_1909_ = lean_unsigned_to_nat(0u);
v___x_1910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1909_);
lean_ctor_set(v___x_1910_, 1, v___x_1908_);
return v___x_1910_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__2(void){
_start:
{
lean_object* v___x_1911_; 
v___x_1911_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1911_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__3(void){
_start:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1912_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__2, &l_Lean_Elab_Tactic_VCGen_run___closed__2_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__2);
v___x_1913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
return v___x_1913_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__4(void){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1914_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__3, &l_Lean_Elab_Tactic_VCGen_run___closed__3_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__3);
v___x_1915_ = lean_unsigned_to_nat(0u);
v___x_1916_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1915_);
lean_ctor_set(v___x_1916_, 1, v___x_1914_);
lean_ctor_set(v___x_1916_, 2, v___x_1914_);
lean_ctor_set(v___x_1916_, 3, v___x_1914_);
return v___x_1916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_run(lean_object* v_goal_1917_, lean_object* v_ctx_1918_, lean_object* v_scope_1919_, lean_object* v_stepLimit_x3f_1920_, lean_object* v_frameDB_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
lean_object* v___x_1932_; lean_object* v___y_1934_; lean_object* v___y_1935_; lean_object* v_a_1936_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___y_1946_; 
v___x_1932_ = lean_unsigned_to_nat(0u);
v___x_1942_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__1, &l_Lean_Elab_Tactic_VCGen_run___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__1);
v___x_1943_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0));
v___x_1944_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__4, &l_Lean_Elab_Tactic_VCGen_run___closed__4_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__4);
if (!lean_is_scalar(v_stepLimit_x3f_1920_))
{
lean_object* v_val_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1979_; 
v_val_1972_ = lean_ctor_get(v_stepLimit_x3f_1920_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v_stepLimit_x3f_1920_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1974_ = v_stepLimit_x3f_1920_;
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_val_1972_);
lean_dec(v_stepLimit_x3f_1920_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
lean_ctor_set_tag(v___x_1974_, 0);
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_val_1972_);
v___x_1977_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
v___y_1946_ = v___x_1977_;
goto v___jp_1945_;
}
}
}
else
{
lean_object* v___x_1971_; 
v___x_1971_ = lean_box(1);
v___y_1946_ = v___x_1971_;
goto v___jp_1945_;
}
v___jp_1933_:
{
lean_object* v_entries_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; uint8_t v_tag_1941_; 
v_entries_1937_ = lean_ctor_get(v___y_1934_, 1);
lean_inc_ref(v_entries_1937_);
lean_dec_ref(v___y_1934_);
v___x_1938_ = lean_array_get_size(v_entries_1937_);
v___x_1939_ = l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(v_entries_1937_, v___x_1932_, v___x_1938_);
lean_dec_ref(v_entries_1937_);
v___x_1940_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1940_, 0, v___y_1935_);
lean_ctor_set(v___x_1940_, 1, v_a_1936_);
lean_ctor_set(v___x_1940_, 2, v___x_1939_);
v_tag_1941_ = 0;
struct lean_results_1 _res = {v___x_1940_, v_tag_1941_};
return _res;
}
v___jp_1945_:
{
lean_object* v_initState_1947_; lean_object* v___f_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
v_initState_1947_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_initState_1947_, 0, v___x_1942_);
lean_ctor_set(v_initState_1947_, 1, v___x_1942_);
lean_ctor_set(v_initState_1947_, 2, v___x_1942_);
lean_ctor_set(v_initState_1947_, 3, v___x_1942_);
lean_ctor_set(v_initState_1947_, 4, v___x_1942_);
lean_ctor_set(v_initState_1947_, 5, v___x_1942_);
lean_ctor_set(v_initState_1947_, 6, v_frameDB_1921_);
lean_ctor_set(v_initState_1947_, 7, v___x_1943_);
lean_ctor_set(v_initState_1947_, 8, v___x_1943_);
lean_ctor_set(v_initState_1947_, 9, v___x_1944_);
lean_ctor_set(v_initState_1947_, 10, v___y_1946_);
lean_ctor_set(v_initState_1947_, 11, v___x_1942_);
v___f_1948_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_run___lam__0___boxed), 14, 4);
lean_closure_set(v___f_1948_, 0, v_initState_1947_);
lean_closure_set(v___f_1948_, 1, v_scope_1919_);
lean_closure_set(v___f_1948_, 2, v_goal_1917_);
lean_closure_set(v___f_1948_, 3, v_ctx_1918_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(v___f_1948_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
lean_object* v_snd_1951_; lean_object* v_frameDB_1952_; lean_object* v_invariants_1953_; lean_object* v_vcs_1954_; size_t v_sz_1955_; size_t v___x_1956_; lean_object* v___y_1957_; uint8_t v___y_1958_; 
v_snd_1951_ = lean_ctor_get(v___y_1949_, 1);
lean_inc(v_snd_1951_);
lean_dec(v___y_1949_);
v_frameDB_1952_ = lean_ctor_get(v_snd_1951_, 6);
lean_inc_ref(v_frameDB_1952_);
v_invariants_1953_ = lean_ctor_get(v_snd_1951_, 7);
lean_inc_ref_n(v_invariants_1953_, 2);
v_vcs_1954_ = lean_ctor_get(v_snd_1951_, 8);
lean_inc_ref(v_vcs_1954_);
lean_dec(v_snd_1951_);
v_sz_1955_ = lean_array_size(v_invariants_1953_);
v___x_1956_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(v_sz_1955_, v___x_1956_, v_invariants_1953_, v_a_1928_);
v___y_1957_ = _res.v0;
v___y_1958_ = _res.v1;
}
if (v___y_1958_ == 0)
{
size_t v_sz_1959_; lean_object* v___y_1960_; uint8_t v___y_1961_; 
lean_dec(v___y_1957_);
v_sz_1959_ = lean_array_size(v_vcs_1954_);
lean_inc_ref(v_vcs_1954_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(v_sz_1959_, v___x_1956_, v_vcs_1954_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_);
v___y_1960_ = _res.v0;
v___y_1961_ = _res.v1;
}
if (v___y_1961_ == 0)
{
lean_object* v___x_1962_; uint8_t v___x_1963_; 
lean_dec(v___y_1960_);
v___x_1962_ = lean_array_get_size(v_vcs_1954_);
v___x_1963_ = lean_nat_dec_lt(v___x_1932_, v___x_1962_);
if (v___x_1963_ == 0)
{
lean_dec_ref(v_vcs_1954_);
v___y_1934_ = v_frameDB_1952_;
v___y_1935_ = v_invariants_1953_;
v_a_1936_ = v___x_1943_;
goto v___jp_1933_;
}
else
{
size_t v___x_1964_; lean_object* v___y_1965_; uint8_t v___y_1966_; 
v___x_1964_ = lean_usize_of_nat(v___x_1962_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(v_vcs_1954_, v___x_1956_, v___x_1964_, v___x_1943_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_);
v___y_1965_ = _res.v0;
v___y_1966_ = _res.v1;
}
lean_dec_ref(v_vcs_1954_);
if (v___y_1966_ == 0)
{
v___y_1934_ = v_frameDB_1952_;
v___y_1935_ = v_invariants_1953_;
v_a_1936_ = v___y_1965_;
goto v___jp_1933_;
}
else
{
uint8_t v_tag_1967_; 
lean_dec_ref(v_invariants_1953_);
lean_dec_ref(v_frameDB_1952_);
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1965_, v_tag_1967_};
return _res;
}
}
}
else
{
uint8_t v_tag_1968_; 
lean_dec_ref(v_vcs_1954_);
lean_dec_ref(v_invariants_1953_);
lean_dec_ref(v_frameDB_1952_);
v_tag_1968_ = 1;
struct lean_results_1 _res = {v___y_1960_, v_tag_1968_};
return _res;
}
}
else
{
uint8_t v_tag_1969_; 
lean_dec_ref(v_vcs_1954_);
lean_dec_ref(v_invariants_1953_);
lean_dec_ref(v_frameDB_1952_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___y_1957_, v_tag_1969_};
return _res;
}
}
else
{
uint8_t v_tag_1970_; 
v_tag_1970_ = 1;
struct lean_results_1 _res = {v___y_1949_, v_tag_1970_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___boxed(lean_object* v_goal_1980_, lean_object* v_ctx_1981_, lean_object* v_scope_1982_, lean_object* v_stepLimit_x3f_1983_, lean_object* v_frameDB_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v_res_1995_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_run(v_goal_1980_, v_ctx_1981_, v_scope_1982_, v_stepLimit_x3f_1983_, v_frameDB_1984_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_);
v_res_1995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1995_, 0, _res.v0);
}
lean_dec(v_a_1993_);
lean_dec_ref(v_a_1992_);
lean_dec(v_a_1991_);
lean_dec_ref(v_a_1990_);
lean_dec(v_a_1989_);
lean_dec_ref(v_a_1988_);
lean_dec(v_a_1987_);
lean_dec_ref(v_a_1986_);
lean_dec(v_a_1985_);
return v_res_1995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0(lean_object* v_mvarId_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(v_mvarId_1996_, v___y_2003_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___boxed(lean_object* v_mvarId_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
lean_object* v_res_2020_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0(v_mvarId_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v_res_2020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2020_, 0, _res.v0);
}
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec(v___y_2012_);
lean_dec_ref(v___y_2011_);
lean_dec(v___y_2010_);
lean_dec(v_mvarId_2009_);
return v_res_2020_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3(lean_object* v_as_2021_, size_t v_sz_2022_, size_t v_i_2023_, lean_object* v_bs_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(v_sz_2022_, v_i_2023_, v_bs_2024_, v___y_2031_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___boxed(lean_object* v_as_2037_, lean_object* v_sz_2038_, lean_object* v_i_2039_, lean_object* v_bs_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_){
_start:
{
size_t v_sz_boxed_2051_; size_t v_i_boxed_2052_; lean_object* v_res_2053_; 
v_sz_boxed_2051_ = lean_unbox_usize(v_sz_2038_);
lean_dec(v_sz_2038_);
v_i_boxed_2052_ = lean_unbox_usize(v_i_2039_);
lean_dec(v_i_2039_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3(v_as_2037_, v_sz_boxed_2051_, v_i_boxed_2052_, v_bs_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
v_res_2053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2053_, 0, _res.v0);
}
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
lean_dec(v___y_2041_);
lean_dec_ref(v_as_2037_);
return v_res_2053_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4(lean_object* v_as_2054_, size_t v_sz_2055_, size_t v_i_2056_, lean_object* v_bs_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(v_sz_2055_, v_i_2056_, v_bs_2057_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___boxed(lean_object* v_as_2070_, lean_object* v_sz_2071_, lean_object* v_i_2072_, lean_object* v_bs_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
size_t v_sz_boxed_2084_; size_t v_i_boxed_2085_; lean_object* v_res_2086_; 
v_sz_boxed_2084_ = lean_unbox_usize(v_sz_2071_);
lean_dec(v_sz_2071_);
v_i_boxed_2085_ = lean_unbox_usize(v_i_2072_);
lean_dec(v_i_2072_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4(v_as_2070_, v_sz_boxed_2084_, v_i_boxed_2085_, v_bs_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_);
v_res_2086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2086_, 0, _res.v0);
}
lean_dec(v___y_2082_);
lean_dec_ref(v___y_2081_);
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v_as_2070_);
return v_res_2086_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Meta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Solve(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_RenameInaccessibles(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Driver(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Solve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_RenameInaccessibles(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_VCGen_Driver(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Meta(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_VCGen_Context(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_VCGen_Solve(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_RenameInaccessibles(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_VCGen_Driver(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_VCGen_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_VCGen_Solve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_RenameInaccessibles(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Driver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_VCGen_Driver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_VCGen_Driver(builtin);
}
#ifdef __cplusplus
}
#endif
