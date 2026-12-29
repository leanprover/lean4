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
lean_object* l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_setTag___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_Tactic_Do_SpecAttr_isSpecInvariantType(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_renameInaccessibles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_MVarId_setKind___redArg(lean_object*, uint8_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_VCGen_cleanupVC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_MVarId_replaceTargetDefEqFast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Elab_Tactic_VCGen_finalizeJoinPoint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_VCGen_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception: "};
static const lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0 = (const lean_object*)&l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___boxed(lean_object**);
static const lean_closure_object l_Lean_Elab_Tactic_VCGen_emitVC___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simp___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_VCGen_emitVC___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_VCGen_emitVC___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_emitVC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_emitVC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_work(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_work___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "vc"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
lean_object* v___x_5_; 
v___x_5_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5_, 0, v_e_1_);
return v___x_5_;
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
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v___x_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_22_, 0, v_fst_9_);
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(v_e_26_, v___y_27_);
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(v_e_30_, v___y_34_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___boxed(lean_object* v_e_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2(v_e_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0(lean_object* v_x_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v___x_56_; 
lean_inc(v___y_50_);
lean_inc_ref(v___y_49_);
v___x_56_ = lean_apply_7(v_x_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, lean_box(0));
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0___boxed(lean_object* v_x_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0(v_x_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(lean_object* v_mvarId_66_, lean_object* v_x_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___f_75_; lean_object* v___x_76_; 
lean_inc(v___y_69_);
lean_inc_ref(v___y_68_);
v___f_75_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_75_, 0, v_x_67_);
lean_closure_set(v___f_75_, 1, v___y_68_);
lean_closure_set(v___f_75_, 2, v___y_69_);
v___x_76_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_66_, v___f_75_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
if (lean_ptr_tag(v___x_76_) == 0)
{
return v___x_76_;
}
else
{
lean_object* v_a_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
v_a_77_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v___x_76_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_a_77_);
lean_dec(v___x_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_a_77_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg___boxed(lean_object* v_mvarId_85_, lean_object* v_x_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(v_mvarId_85_, v_x_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4(lean_object* v_00_u03b1_95_, lean_object* v_mvarId_96_, lean_object* v_x_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(v_mvarId_96_, v_x_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___boxed(lean_object* v_00_u03b1_106_, lean_object* v_mvarId_107_, lean_object* v_x_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4(v_00_u03b1_106_, v_mvarId_107_, v_x_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0(lean_object* v___x_117_, uint8_t v___x_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_117_, v___x_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0___boxed(lean_object* v___x_127_, lean_object* v___x_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
uint8_t v___x_17621__boxed_136_; lean_object* v_res_137_; 
v___x_17621__boxed_136_ = lean_unbox(v___x_128_);
v_res_137_ = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0(v___x_127_, v___x_17621__boxed_136_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1(lean_object* v___x_138_, lean_object* v_mv_139_, lean_object* v_fst_140_, lean_object* v_snd_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v_toCold_149_; lean_object* v_currRecDepth_150_; lean_object* v_ref_151_; uint16_t v_optionFlags_152_; uint8_t v_suppressElabErrors_153_; uint8_t v_checkDeprecated_154_; uint8_t v_isRecordingDeps_155_; lean_object* v_ref_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v_toCold_149_ = lean_ctor_get(v___y_146_, 0);
v_currRecDepth_150_ = lean_ctor_get(v___y_146_, 1);
v_ref_151_ = lean_ctor_get(v___y_146_, 2);
v_optionFlags_152_ = lean_ctor_get_uint16(v___y_146_, sizeof(void*)*3);
v_suppressElabErrors_153_ = lean_ctor_get_uint8(v___y_146_, sizeof(void*)*3 + 2);
v_checkDeprecated_154_ = lean_ctor_get_uint8(v___y_146_, sizeof(void*)*3 + 3);
v_isRecordingDeps_155_ = lean_ctor_get_uint8(v___y_146_, sizeof(void*)*3 + 4);
v_ref_156_ = l_Lean_replaceRef(v___x_138_, v_ref_151_);
lean_inc(v_currRecDepth_150_);
lean_inc_ref(v_toCold_149_);
v___x_157_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_157_, 0, v_toCold_149_);
lean_ctor_set(v___x_157_, 1, v_currRecDepth_150_);
lean_ctor_set(v___x_157_, 2, v_ref_156_);
lean_ctor_set_uint16(v___x_157_, sizeof(void*)*3, v_optionFlags_152_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*3 + 2, v_suppressElabErrors_153_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*3 + 3, v_checkDeprecated_154_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*3 + 4, v_isRecordingDeps_155_);
v___x_158_ = l_Lean_Elab_Tactic_renameInaccessibles(v_mv_139_, v_fst_140_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___x_157_, v___y_147_);
lean_dec_ref_known(v___x_157_, 3);
if (lean_ptr_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v___x_160_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc_n(v_a_159_, 2);
lean_dec_ref_known(v___x_158_, 1);
v___x_160_ = l_Lean_MVarId_getType(v_a_159_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
if (lean_ptr_tag(v___x_160_) == 0)
{
lean_object* v_a_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_177_; 
v_a_161_ = lean_ctor_get(v___x_160_, 0);
v_isSharedCheck_177_ = !lean_is_exclusive(v___x_160_);
if (v_isSharedCheck_177_ == 0)
{
v___x_163_ = v___x_160_;
v_isShared_164_ = v_isSharedCheck_177_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_a_161_);
lean_dec(v___x_160_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_177_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_166_; 
if (v_isShared_164_ == 0)
{
lean_ctor_set_tag(v___x_163_, 1);
v___x_166_ = v___x_163_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_a_161_);
v___x_166_ = v_reuseFailAlloc_176_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
uint8_t v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; lean_object* v___x_173_; lean_object* v___f_174_; lean_object* v___x_175_; 
v___x_167_ = 1;
v___x_168_ = lean_box(0);
v___x_169_ = lean_box(v___x_167_);
v___x_170_ = lean_box(v___x_167_);
v___x_171_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_171_, 0, v_snd_141_);
lean_closure_set(v___x_171_, 1, v___x_166_);
lean_closure_set(v___x_171_, 2, v___x_169_);
lean_closure_set(v___x_171_, 3, v___x_170_);
lean_closure_set(v___x_171_, 4, v___x_168_);
v___x_172_ = 1;
v___x_173_ = lean_box(v___x_172_);
v___f_174_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__0___boxed), 9, 2);
lean_closure_set(v___f_174_, 0, v___x_171_);
lean_closure_set(v___f_174_, 1, v___x_173_);
v___x_175_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__4___redArg(v_a_159_, v___f_174_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
return v___x_175_;
}
}
}
else
{
lean_dec(v_a_159_);
lean_dec(v_snd_141_);
return v___x_160_;
}
}
else
{
lean_object* v_a_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_185_; 
lean_dec(v_snd_141_);
v_a_178_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_185_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_185_ == 0)
{
v___x_180_ = v___x_158_;
v_isShared_181_ = v_isSharedCheck_185_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_a_178_);
lean_dec(v___x_158_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_185_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_183_; 
if (v_isShared_181_ == 0)
{
v___x_183_ = v___x_180_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v_a_178_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1___boxed(lean_object* v___x_186_, lean_object* v_mv_187_, lean_object* v_fst_188_, lean_object* v_snd_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1(v___x_186_, v_mv_187_, v_fst_188_, v_snd_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___x_186_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(lean_object* v_elabRhs_198_, lean_object* v_termCtx_199_, lean_object* v___x_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_Lean_Elab_Term_TermElabM_run___redArg(v_elabRhs_198_, v_termCtx_199_, v___x_200_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
if (lean_ptr_tag(v___x_208_) == 0)
{
lean_object* v_a_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_217_; 
v_a_209_ = lean_ctor_get(v___x_208_, 0);
v_isSharedCheck_217_ = !lean_is_exclusive(v___x_208_);
if (v_isSharedCheck_217_ == 0)
{
v___x_211_ = v___x_208_;
v_isShared_212_ = v_isSharedCheck_217_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_a_209_);
lean_dec(v___x_208_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_217_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v_fst_213_; lean_object* v___x_215_; 
v_fst_213_ = lean_ctor_get(v_a_209_, 0);
lean_inc(v_fst_213_);
lean_dec(v_a_209_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 0, v_fst_213_);
v___x_215_ = v___x_211_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v_fst_213_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
else
{
lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_225_; 
v_a_218_ = lean_ctor_get(v___x_208_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v___x_208_);
if (v_isSharedCheck_225_ == 0)
{
v___x_220_ = v___x_208_;
v_isShared_221_ = v_isSharedCheck_225_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_dec(v___x_208_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_225_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_223_; 
if (v_isShared_221_ == 0)
{
v___x_223_ = v___x_220_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v_a_218_);
v___x_223_ = v_reuseFailAlloc_224_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
return v___x_223_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2___boxed(lean_object* v_elabRhs_226_, lean_object* v_termCtx_227_, lean_object* v___x_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(v_elabRhs_226_, v_termCtx_227_, v___x_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
lean_dec(v___y_232_);
lean_dec_ref(v___y_231_);
lean_dec(v___y_230_);
lean_dec_ref(v___y_229_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(lean_object* v_x_237_, lean_object* v_x_238_, lean_object* v_x_239_, lean_object* v_x_240_){
_start:
{
lean_object* v_ks_241_; lean_object* v_vs_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_266_; 
v_ks_241_ = lean_ctor_get(v_x_237_, 0);
v_vs_242_ = lean_ctor_get(v_x_237_, 1);
v_isSharedCheck_266_ = !lean_is_exclusive(v_x_237_);
if (v_isSharedCheck_266_ == 0)
{
v___x_244_ = v_x_237_;
v_isShared_245_ = v_isSharedCheck_266_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_vs_242_);
lean_inc(v_ks_241_);
lean_dec(v_x_237_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_266_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_246_ = lean_array_get_size(v_ks_241_);
v___x_247_ = lean_nat_dec_lt(v_x_238_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_251_; 
lean_dec(v_x_238_);
v___x_248_ = lean_array_push(v_ks_241_, v_x_239_);
v___x_249_ = lean_array_push(v_vs_242_, v_x_240_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 1, v___x_249_);
lean_ctor_set(v___x_244_, 0, v___x_248_);
v___x_251_ = v___x_244_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v___x_249_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
else
{
lean_object* v_k_x27_253_; uint8_t v___x_254_; 
v_k_x27_253_ = lean_array_fget_borrowed(v_ks_241_, v_x_238_);
v___x_254_ = l_Lean_instBEqMVarId_beq(v_x_239_, v_k_x27_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_256_; 
if (v_isShared_245_ == 0)
{
v___x_256_ = v___x_244_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_ks_241_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_vs_242_);
v___x_256_ = v_reuseFailAlloc_260_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = lean_unsigned_to_nat(1u);
v___x_258_ = lean_nat_add(v_x_238_, v___x_257_);
lean_dec(v_x_238_);
v_x_237_ = v___x_256_;
v_x_238_ = v___x_258_;
goto _start;
}
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_264_; 
v___x_261_ = lean_array_fset(v_ks_241_, v_x_238_, v_x_239_);
v___x_262_ = lean_array_fset(v_vs_242_, v_x_238_, v_x_240_);
lean_dec(v_x_238_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 1, v___x_262_);
lean_ctor_set(v___x_244_, 0, v___x_261_);
v___x_264_ = v___x_244_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_261_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v___x_262_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(lean_object* v_n_267_, lean_object* v_k_268_, lean_object* v_v_269_){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(v_n_267_, v___x_270_, v_k_268_, v_v_269_);
return v___x_271_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(lean_object* v_x_273_, size_t v_x_274_, size_t v_x_275_, lean_object* v_x_276_, lean_object* v_x_277_){
_start:
{
if (lean_ptr_tag(v_x_273_) == 0)
{
lean_object* v_es_278_; size_t v___x_279_; size_t v___x_280_; lean_object* v_j_281_; lean_object* v___x_282_; uint8_t v___x_283_; 
v_es_278_ = lean_ctor_get(v_x_273_, 0);
v___x_279_ = ((size_t)31ULL);
v___x_280_ = lean_usize_land(v_x_274_, v___x_279_);
v_j_281_ = lean_usize_to_nat(v___x_280_);
v___x_282_ = lean_array_get_size(v_es_278_);
v___x_283_ = lean_nat_dec_lt(v_j_281_, v___x_282_);
if (v___x_283_ == 0)
{
lean_dec(v_j_281_);
lean_dec(v_x_277_);
lean_dec(v_x_276_);
return v_x_273_;
}
else
{
lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_323_; 
lean_inc_ref(v_es_278_);
v_isSharedCheck_323_ = !lean_is_exclusive(v_x_273_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; 
v_unused_324_ = lean_ctor_get(v_x_273_, 0);
lean_dec(v_unused_324_);
v___x_285_ = v_x_273_;
v_isShared_286_ = v_isSharedCheck_323_;
goto v_resetjp_284_;
}
else
{
lean_dec(v_x_273_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_323_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v_xs_287_; lean_object* v_v_288_; lean_object* v___x_289_; lean_object* v_xs_x27_290_; lean_object* v___y_292_; 
v_xs_287_ = lean_ensure_exclusive_array(v_es_278_);
v_v_288_ = lean_array_fget_borrowed(v_xs_287_, v_j_281_);
v___x_289_ = lean_box(0);
v_xs_x27_290_ = lean_array_fset_exclusive_no_dec(v_xs_287_, v_j_281_, v___x_289_);
switch(lean_obj_tag(v_v_288_))
{
case 0:
{
lean_object* v_key_297_; lean_object* v_val_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_308_; 
v_key_297_ = lean_ctor_get(v_v_288_, 0);
v_val_298_ = lean_ctor_get(v_v_288_, 1);
v_isSharedCheck_308_ = !lean_is_exclusive(v_v_288_);
if (v_isSharedCheck_308_ == 0)
{
v___x_300_ = v_v_288_;
v_isShared_301_ = v_isSharedCheck_308_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_val_298_);
lean_inc(v_key_297_);
lean_dec(v_v_288_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_308_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
uint8_t v___x_302_; 
v___x_302_ = l_Lean_instBEqMVarId_beq(v_x_276_, v_key_297_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; 
lean_del_object(v___x_300_);
v___x_303_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_297_, v_val_298_, v_x_276_, v_x_277_);
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
v___y_292_ = v___x_304_;
goto v___jp_291_;
}
else
{
lean_object* v___x_306_; 
lean_dec(v_val_298_);
lean_dec(v_key_297_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 1, v_x_277_);
lean_ctor_set(v___x_300_, 0, v_x_276_);
v___x_306_ = v___x_300_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_x_276_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_x_277_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
v___y_292_ = v___x_306_;
goto v___jp_291_;
}
}
}
}
case 1:
{
lean_object* v_node_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_321_; 
v_node_309_ = lean_ctor_get(v_v_288_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v_v_288_);
if (v_isSharedCheck_321_ == 0)
{
v___x_311_ = v_v_288_;
v_isShared_312_ = v_isSharedCheck_321_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_node_309_);
lean_dec(v_v_288_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_321_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_313_ = ((size_t)5ULL);
v___x_314_ = lean_usize_shift_right(v_x_274_, v___x_313_);
v___x_315_ = ((size_t)1ULL);
v___x_316_ = lean_usize_add(v_x_275_, v___x_315_);
v___x_317_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_node_309_, v___x_314_, v___x_316_, v_x_276_, v_x_277_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_317_);
v___x_319_ = v___x_311_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
v___y_292_ = v___x_319_;
goto v___jp_291_;
}
}
}
case 2:
{
lean_object* v___x_322_; 
v___x_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_322_, 0, v_x_276_);
lean_ctor_set(v___x_322_, 1, v_x_277_);
v___y_292_ = v___x_322_;
goto v___jp_291_;
}
default: LEAN_UNREACHABLE();
}
v___jp_291_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_array_fset(v_xs_x27_290_, v_j_281_, v___y_292_);
lean_dec(v_j_281_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 0, v___x_293_);
v___x_295_ = v___x_285_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
}
else
{
lean_object* v_ks_325_; lean_object* v_vs_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_344_; 
v_ks_325_ = lean_ctor_get(v_x_273_, 0);
v_vs_326_ = lean_ctor_get(v_x_273_, 1);
v_isSharedCheck_344_ = !lean_is_exclusive(v_x_273_);
if (v_isSharedCheck_344_ == 0)
{
v___x_328_ = v_x_273_;
v_isShared_329_ = v_isSharedCheck_344_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_vs_326_);
lean_inc(v_ks_325_);
lean_dec(v_x_273_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_344_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_331_; 
if (v_isShared_329_ == 0)
{
v___x_331_ = v___x_328_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_ks_325_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_vs_326_);
v___x_331_ = v_reuseFailAlloc_343_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
lean_object* v_newNode_332_; size_t v___x_333_; uint8_t v___x_334_; 
v_newNode_332_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(v___x_331_, v_x_276_, v_x_277_);
v___x_333_ = ((size_t)7ULL);
v___x_334_ = lean_usize_dec_le(v___x_333_, v_x_275_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_335_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_332_);
v___x_336_ = lean_unsigned_to_nat(4u);
v___x_337_ = lean_nat_dec_lt(v___x_335_, v___x_336_);
lean_dec(v___x_335_);
if (v___x_337_ == 0)
{
lean_object* v_ks_338_; lean_object* v_vs_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v_ks_338_ = lean_ctor_get(v_newNode_332_, 0);
lean_inc_ref(v_ks_338_);
v_vs_339_ = lean_ctor_get(v_newNode_332_, 1);
lean_inc_ref(v_vs_339_);
lean_dec_ref(v_newNode_332_);
v___x_340_ = lean_unsigned_to_nat(0u);
v___x_341_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___closed__0);
v___x_342_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(v_x_275_, v_ks_338_, v_vs_339_, v___x_340_, v___x_341_);
lean_dec_ref(v_vs_339_);
lean_dec_ref(v_ks_338_);
return v___x_342_;
}
else
{
return v_newNode_332_;
}
}
else
{
return v_newNode_332_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(size_t v_depth_345_, lean_object* v_keys_346_, lean_object* v_vals_347_, lean_object* v_i_348_, lean_object* v_entries_349_){
_start:
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = lean_array_get_size(v_keys_346_);
v___x_351_ = lean_nat_dec_lt(v_i_348_, v___x_350_);
if (v___x_351_ == 0)
{
lean_dec(v_i_348_);
return v_entries_349_;
}
else
{
lean_object* v_k_352_; lean_object* v_v_353_; uint64_t v___x_354_; size_t v_h_355_; size_t v___x_356_; lean_object* v___x_357_; size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v_h_361_; lean_object* v___x_362_; lean_object* v___x_363_; 
v_k_352_ = lean_array_fget_borrowed(v_keys_346_, v_i_348_);
v_v_353_ = lean_array_fget_borrowed(v_vals_347_, v_i_348_);
v___x_354_ = l_Lean_instHashableMVarId_hash(v_k_352_);
v_h_355_ = lean_uint64_to_usize(v___x_354_);
v___x_356_ = ((size_t)5ULL);
v___x_357_ = lean_unsigned_to_nat(1u);
v___x_358_ = ((size_t)1ULL);
v___x_359_ = lean_usize_sub(v_depth_345_, v___x_358_);
v___x_360_ = lean_usize_mul(v___x_356_, v___x_359_);
v_h_361_ = lean_usize_shift_right(v_h_355_, v___x_360_);
v___x_362_ = lean_nat_add(v_i_348_, v___x_357_);
lean_dec(v_i_348_);
lean_inc(v_v_353_);
lean_inc(v_k_352_);
v___x_363_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_entries_349_, v_h_361_, v_depth_345_, v_k_352_, v_v_353_);
v_i_348_ = v___x_362_;
v_entries_349_ = v___x_363_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg___boxed(lean_object* v_depth_365_, lean_object* v_keys_366_, lean_object* v_vals_367_, lean_object* v_i_368_, lean_object* v_entries_369_){
_start:
{
size_t v_depth_boxed_370_; lean_object* v_res_371_; 
v_depth_boxed_370_ = lean_unbox_usize(v_depth_365_);
lean_dec(v_depth_365_);
v_res_371_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(v_depth_boxed_370_, v_keys_366_, v_vals_367_, v_i_368_, v_entries_369_);
lean_dec_ref(v_vals_367_);
lean_dec_ref(v_keys_366_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_x_372_, lean_object* v_x_373_, lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_x_376_){
_start:
{
size_t v_x_17873__boxed_377_; size_t v_x_17874__boxed_378_; lean_object* v_res_379_; 
v_x_17873__boxed_377_ = lean_unbox_usize(v_x_373_);
lean_dec(v_x_373_);
v_x_17874__boxed_378_ = lean_unbox_usize(v_x_374_);
lean_dec(v_x_374_);
v_res_379_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_x_372_, v_x_17873__boxed_377_, v_x_17874__boxed_378_, v_x_375_, v_x_376_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(lean_object* v_x_380_, lean_object* v_x_381_, lean_object* v_x_382_){
_start:
{
uint64_t v___x_383_; size_t v___x_384_; size_t v___x_385_; lean_object* v___x_386_; 
v___x_383_ = l_Lean_instHashableMVarId_hash(v_x_381_);
v___x_384_ = lean_uint64_to_usize(v___x_383_);
v___x_385_ = ((size_t)1ULL);
v___x_386_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_x_380_, v___x_384_, v___x_385_, v_x_381_, v_x_382_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(lean_object* v_mvarId_387_, lean_object* v_val_388_, lean_object* v___y_389_){
_start:
{
lean_object* v___x_391_; lean_object* v_mctx_392_; lean_object* v_cache_393_; lean_object* v_zetaDeltaFVarIds_394_; lean_object* v_postponed_395_; lean_object* v_diag_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_425_; 
v___x_391_ = lean_st_ref_take(v___y_389_);
v_mctx_392_ = lean_ctor_get(v___x_391_, 0);
v_cache_393_ = lean_ctor_get(v___x_391_, 1);
v_zetaDeltaFVarIds_394_ = lean_ctor_get(v___x_391_, 2);
v_postponed_395_ = lean_ctor_get(v___x_391_, 3);
v_diag_396_ = lean_ctor_get(v___x_391_, 4);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_391_);
if (v_isSharedCheck_425_ == 0)
{
v___x_398_ = v___x_391_;
v_isShared_399_ = v_isSharedCheck_425_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_diag_396_);
lean_inc(v_postponed_395_);
lean_inc(v_zetaDeltaFVarIds_394_);
lean_inc(v_cache_393_);
lean_inc(v_mctx_392_);
lean_dec(v___x_391_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_425_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v_depth_400_; lean_object* v_levelAssignDepth_401_; lean_object* v_lmvarCounter_402_; lean_object* v_mvarCounter_403_; lean_object* v_lDecls_404_; lean_object* v_decls_405_; lean_object* v_userNames_406_; lean_object* v_lAssignment_407_; lean_object* v_eAssignment_408_; lean_object* v_dAssignment_409_; lean_object* v_instanceTypedMVars_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_424_; 
v_depth_400_ = lean_ctor_get(v_mctx_392_, 0);
v_levelAssignDepth_401_ = lean_ctor_get(v_mctx_392_, 1);
v_lmvarCounter_402_ = lean_ctor_get(v_mctx_392_, 2);
v_mvarCounter_403_ = lean_ctor_get(v_mctx_392_, 3);
v_lDecls_404_ = lean_ctor_get(v_mctx_392_, 4);
v_decls_405_ = lean_ctor_get(v_mctx_392_, 5);
v_userNames_406_ = lean_ctor_get(v_mctx_392_, 6);
v_lAssignment_407_ = lean_ctor_get(v_mctx_392_, 7);
v_eAssignment_408_ = lean_ctor_get(v_mctx_392_, 8);
v_dAssignment_409_ = lean_ctor_get(v_mctx_392_, 9);
v_instanceTypedMVars_410_ = lean_ctor_get(v_mctx_392_, 10);
v_isSharedCheck_424_ = !lean_is_exclusive(v_mctx_392_);
if (v_isSharedCheck_424_ == 0)
{
v___x_412_ = v_mctx_392_;
v_isShared_413_ = v_isSharedCheck_424_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_instanceTypedMVars_410_);
lean_inc(v_dAssignment_409_);
lean_inc(v_eAssignment_408_);
lean_inc(v_lAssignment_407_);
lean_inc(v_userNames_406_);
lean_inc(v_decls_405_);
lean_inc(v_lDecls_404_);
lean_inc(v_mvarCounter_403_);
lean_inc(v_lmvarCounter_402_);
lean_inc(v_levelAssignDepth_401_);
lean_inc(v_depth_400_);
lean_dec(v_mctx_392_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_424_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_417_; 
v___x_414_ = lean_box(0);
v___x_415_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(v_eAssignment_408_, v_mvarId_387_, v_val_388_);
if (v_isShared_413_ == 0)
{
lean_ctor_set(v___x_412_, 8, v___x_415_);
v___x_417_ = v___x_412_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v_depth_400_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_levelAssignDepth_401_);
lean_ctor_set(v_reuseFailAlloc_423_, 2, v_lmvarCounter_402_);
lean_ctor_set(v_reuseFailAlloc_423_, 3, v_mvarCounter_403_);
lean_ctor_set(v_reuseFailAlloc_423_, 4, v_lDecls_404_);
lean_ctor_set(v_reuseFailAlloc_423_, 5, v_decls_405_);
lean_ctor_set(v_reuseFailAlloc_423_, 6, v_userNames_406_);
lean_ctor_set(v_reuseFailAlloc_423_, 7, v_lAssignment_407_);
lean_ctor_set(v_reuseFailAlloc_423_, 8, v___x_415_);
lean_ctor_set(v_reuseFailAlloc_423_, 9, v_dAssignment_409_);
lean_ctor_set(v_reuseFailAlloc_423_, 10, v_instanceTypedMVars_410_);
v___x_417_ = v_reuseFailAlloc_423_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_419_; 
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v___x_417_);
v___x_419_ = v___x_398_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_cache_393_);
lean_ctor_set(v_reuseFailAlloc_422_, 2, v_zetaDeltaFVarIds_394_);
lean_ctor_set(v_reuseFailAlloc_422_, 3, v_postponed_395_);
lean_ctor_set(v_reuseFailAlloc_422_, 4, v_diag_396_);
v___x_419_ = v_reuseFailAlloc_422_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = lean_st_ref_put(v___y_389_, v___x_419_);
v___x_421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_421_, 0, v___x_414_);
return v___x_421_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg___boxed(lean_object* v_mvarId_426_, lean_object* v_val_427_, lean_object* v___y_428_, lean_object* v___y_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(v_mvarId_426_, v_val_427_, v___y_428_);
lean_dec(v___y_428_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(lean_object* v_a_431_, lean_object* v_x_432_){
_start:
{
if (!lean_is_scalar(v_x_432_))
{
lean_object* v_key_434_; lean_object* v_value_435_; lean_object* v_tail_436_; uint8_t v___x_437_; 
v_key_434_ = lean_ctor_get(v_x_432_, 0);
v_value_435_ = lean_ctor_get(v_x_432_, 1);
v_tail_436_ = lean_ctor_get(v_x_432_, 2);
v___x_437_ = lean_nat_dec_eq(v_key_434_, v_a_431_);
if (v___x_437_ == 0)
{
v_x_432_ = v_tail_436_;
goto _start;
}
else
{
lean_object* v___x_439_; 
lean_inc(v_value_435_);
v___x_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_439_, 0, v_value_435_);
return v___x_439_;
}
}
else
{
lean_object* v___x_433_; 
v___x_433_ = lean_box(0);
return v___x_433_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg___boxed(lean_object* v_a_440_, lean_object* v_x_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(v_a_440_, v_x_441_);
lean_dec(v_x_441_);
lean_dec(v_a_440_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(lean_object* v_m_443_, lean_object* v_a_444_){
_start:
{
lean_object* v_buckets_445_; lean_object* v___x_446_; uint64_t v___x_447_; uint64_t v___x_448_; uint64_t v___x_449_; uint64_t v_fold_450_; uint64_t v___x_451_; uint64_t v___x_452_; uint64_t v___x_453_; size_t v___x_454_; size_t v___x_455_; size_t v___x_456_; size_t v___x_457_; size_t v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v_buckets_445_ = lean_ctor_get(v_m_443_, 1);
v___x_446_ = lean_array_get_size(v_buckets_445_);
v___x_447_ = lean_uint64_of_nat(v_a_444_);
v___x_448_ = 32ULL;
v___x_449_ = lean_uint64_shift_right(v___x_447_, v___x_448_);
v_fold_450_ = lean_uint64_xor(v___x_447_, v___x_449_);
v___x_451_ = 16ULL;
v___x_452_ = lean_uint64_shift_right(v_fold_450_, v___x_451_);
v___x_453_ = lean_uint64_xor(v_fold_450_, v___x_452_);
v___x_454_ = lean_uint64_to_usize(v___x_453_);
v___x_455_ = lean_usize_of_nat(v___x_446_);
v___x_456_ = ((size_t)1ULL);
v___x_457_ = lean_usize_sub(v___x_455_, v___x_456_);
v___x_458_ = lean_usize_land(v___x_454_, v___x_457_);
v___x_459_ = lean_array_uget_borrowed(v_buckets_445_, v___x_458_);
v___x_460_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(v_a_444_, v___x_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg___boxed(lean_object* v_m_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(v_m_461_, v_a_462_);
lean_dec(v_a_462_);
lean_dec_ref(v_m_461_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(lean_object* v_msgData_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v___x_470_; lean_object* v_env_471_; uint8_t v___x_472_; lean_object* v_env_473_; lean_object* v___x_474_; lean_object* v_toCold_475_; lean_object* v_mctx_476_; lean_object* v_lctx_477_; lean_object* v_options_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_470_ = lean_st_ref_get(v___y_468_);
v_env_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc_ref(v_env_471_);
lean_dec(v___x_470_);
v___x_472_ = 0;
v_env_473_ = l_Lean_Environment_setRecordingDeps(v_env_471_, v___x_472_);
v___x_474_ = lean_st_ref_get(v___y_466_);
v_toCold_475_ = lean_ctor_get(v___y_467_, 0);
v_mctx_476_ = lean_ctor_get(v___x_474_, 0);
lean_inc_ref(v_mctx_476_);
lean_dec(v___x_474_);
v_lctx_477_ = lean_ctor_get(v___y_465_, 2);
v_options_478_ = lean_ctor_get(v_toCold_475_, 2);
lean_inc_ref(v_options_478_);
lean_inc_ref(v_lctx_477_);
v___x_479_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_479_, 0, v_env_473_);
lean_ctor_set(v___x_479_, 1, v_mctx_476_);
lean_ctor_set(v___x_479_, 2, v_lctx_477_);
lean_ctor_set(v___x_479_, 3, v_options_478_);
v___x_480_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v_msgData_464_);
v___x_481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_481_, 0, v___x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_msgData_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(v_msgData_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
return v_res_488_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(lean_object* v_opts_489_, lean_object* v_opt_490_){
_start:
{
lean_object* v_name_491_; lean_object* v_defValue_492_; lean_object* v_map_493_; lean_object* v___x_494_; 
v_name_491_ = lean_ctor_get(v_opt_490_, 0);
v_defValue_492_ = lean_ctor_get(v_opt_490_, 1);
v_map_493_ = lean_ctor_get(v_opts_489_, 0);
v___x_494_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_493_, v_name_491_);
if (!lean_is_scalar(v___x_494_))
{
lean_object* v_val_496_; 
v_val_496_ = lean_ctor_get(v___x_494_, 0);
lean_inc(v_val_496_);
lean_dec_ref_known(v___x_494_, 1);
if (lean_obj_tag(v_val_496_) == 1)
{
uint8_t v_v_497_; 
v_v_497_ = lean_ctor_get_uint8(v_val_496_, 0);
lean_dec_ref_known(v_val_496_, 0);
return v_v_497_;
}
else
{
uint8_t v___x_498_; 
lean_dec(v_val_496_);
v___x_498_ = lean_unbox(v_defValue_492_);
return v___x_498_;
}
}
else
{
uint8_t v___x_495_; 
v___x_495_ = lean_unbox(v_defValue_492_);
return v___x_495_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_opts_499_, lean_object* v_opt_500_){
_start:
{
uint8_t v_res_501_; lean_object* v_r_502_; 
v_res_501_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(v_opts_499_, v_opt_500_);
lean_dec_ref(v_opt_500_);
lean_dec_ref(v_opts_499_);
v_r_502_ = lean_box(v_res_501_);
return v_r_502_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0(uint8_t v_suppressElabErrors_511_, lean_object* v_x_512_){
_start:
{
if (lean_obj_tag(v_x_512_) == 1)
{
lean_object* v_pre_513_; 
v_pre_513_ = lean_ctor_get(v_x_512_, 0);
switch(lean_obj_tag(v_pre_513_))
{
case 1:
{
lean_object* v_pre_514_; 
v_pre_514_ = lean_ctor_get(v_pre_513_, 0);
switch(lean_obj_tag(v_pre_514_))
{
case 0:
{
lean_object* v_str_515_; lean_object* v_str_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v_str_515_ = lean_ctor_get(v_x_512_, 1);
v_str_516_ = lean_ctor_get(v_pre_513_, 1);
v___x_517_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__0));
v___x_518_ = lean_string_dec_eq(v_str_516_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__1));
v___x_520_ = lean_string_dec_eq(v_str_516_, v___x_519_);
if (v___x_520_ == 0)
{
return v___x_520_;
}
else
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__2));
v___x_522_ = lean_string_dec_eq(v_str_515_, v___x_521_);
if (v___x_522_ == 0)
{
return v___x_522_;
}
else
{
return v_suppressElabErrors_511_;
}
}
}
else
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__3));
v___x_524_ = lean_string_dec_eq(v_str_515_, v___x_523_);
if (v___x_524_ == 0)
{
return v___x_524_;
}
else
{
return v_suppressElabErrors_511_;
}
}
}
case 1:
{
lean_object* v_pre_525_; 
v_pre_525_ = lean_ctor_get(v_pre_514_, 0);
if (lean_obj_tag(v_pre_525_) == 0)
{
lean_object* v_str_526_; lean_object* v_str_527_; lean_object* v_str_528_; lean_object* v___x_529_; uint8_t v___x_530_; 
v_str_526_ = lean_ctor_get(v_x_512_, 1);
v_str_527_ = lean_ctor_get(v_pre_513_, 1);
v_str_528_ = lean_ctor_get(v_pre_514_, 1);
v___x_529_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__4));
v___x_530_ = lean_string_dec_eq(v_str_528_, v___x_529_);
if (v___x_530_ == 0)
{
return v___x_530_;
}
else
{
lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_531_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__5));
v___x_532_ = lean_string_dec_eq(v_str_527_, v___x_531_);
if (v___x_532_ == 0)
{
return v___x_532_;
}
else
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__6));
v___x_534_ = lean_string_dec_eq(v_str_526_, v___x_533_);
if (v___x_534_ == 0)
{
return v___x_534_;
}
else
{
return v_suppressElabErrors_511_;
}
}
}
}
else
{
uint8_t v___x_535_; 
v___x_535_ = 0;
return v___x_535_;
}
}
default: 
{
uint8_t v___x_536_; 
v___x_536_ = 0;
return v___x_536_;
}
}
}
case 0:
{
lean_object* v_str_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v_str_537_ = lean_ctor_get(v_x_512_, 1);
v___x_538_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___closed__7));
v___x_539_ = lean_string_dec_eq(v_str_537_, v___x_538_);
if (v___x_539_ == 0)
{
return v___x_539_;
}
else
{
return v_suppressElabErrors_511_;
}
}
default: 
{
uint8_t v___x_540_; 
v___x_540_ = 0;
return v___x_540_;
}
}
}
else
{
uint8_t v___x_541_; 
v___x_541_ = 0;
return v___x_541_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_542_, lean_object* v_x_543_){
_start:
{
uint8_t v_suppressElabErrors_boxed_544_; uint8_t v_res_545_; lean_object* v_r_546_; 
v_suppressElabErrors_boxed_544_ = lean_unbox(v_suppressElabErrors_542_);
v_res_545_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0(v_suppressElabErrors_boxed_544_, v_x_543_);
lean_dec(v_x_543_);
v_r_546_ = lean_box(v_res_545_);
return v_r_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(lean_object* v_ref_548_, lean_object* v_msgData_549_, uint8_t v_severity_550_, uint8_t v_isSilent_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
uint8_t v___y_558_; lean_object* v___y_559_; lean_object* v___y_560_; lean_object* v___y_561_; uint8_t v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v_toCold_565_; lean_object* v___y_566_; lean_object* v___y_595_; lean_object* v___y_596_; uint8_t v___y_597_; uint8_t v___y_598_; lean_object* v___y_599_; uint8_t v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; uint8_t v___y_622_; lean_object* v___y_623_; lean_object* v___y_624_; uint8_t v___y_625_; uint8_t v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; uint8_t v___y_632_; uint8_t v___y_633_; uint8_t v___x_643_; uint8_t v___y_645_; uint8_t v___x_651_; 
v___x_643_ = 2;
v___x_651_ = l_Lean_instBEqMessageSeverity_beq(v_severity_550_, v___x_643_);
if (v___x_651_ == 0)
{
v___y_645_ = v___x_651_;
goto v___jp_644_;
}
else
{
uint8_t v___x_652_; 
lean_inc_ref(v_msgData_549_);
v___x_652_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_549_);
if (v___x_652_ == 0)
{
v___y_645_ = v___x_652_;
goto v___jp_644_;
}
else
{
lean_object* v___x_653_; lean_object* v___x_654_; 
lean_dec_ref(v_msgData_549_);
v___x_653_ = lean_box(0);
v___x_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
return v___x_654_;
}
}
v___jp_557_:
{
lean_object* v_currNamespace_567_; lean_object* v_openDecls_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v_env_573_; lean_object* v_nextMacroScope_574_; lean_object* v_ngen_575_; lean_object* v_auxDeclNGen_576_; lean_object* v_traceState_577_; lean_object* v_cache_578_; lean_object* v_recordedDeps_579_; lean_object* v_messages_580_; lean_object* v_infoState_581_; lean_object* v_snapshotTasks_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_593_; 
v_currNamespace_567_ = lean_ctor_get(v_toCold_565_, 4);
v_openDecls_568_ = lean_ctor_get(v_toCold_565_, 5);
lean_inc(v_openDecls_568_);
lean_inc(v_currNamespace_567_);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v_currNamespace_567_);
lean_ctor_set(v___x_569_, 1, v_openDecls_568_);
v___x_570_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v___y_559_);
lean_inc_ref(v___y_561_);
lean_inc_ref(v___y_560_);
v___x_571_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_571_, 0, v___y_560_);
lean_ctor_set(v___x_571_, 1, v___y_563_);
lean_ctor_set(v___x_571_, 2, v___y_564_);
lean_ctor_set(v___x_571_, 3, v___y_561_);
lean_ctor_set(v___x_571_, 4, v___x_570_);
lean_ctor_set_uint8(v___x_571_, sizeof(void*)*5, v___y_558_);
lean_ctor_set_uint8(v___x_571_, sizeof(void*)*5 + 1, v___y_562_);
lean_ctor_set_uint8(v___x_571_, sizeof(void*)*5 + 2, v_isSilent_551_);
v___x_572_ = lean_st_ref_take(v___y_566_);
v_env_573_ = lean_ctor_get(v___x_572_, 0);
v_nextMacroScope_574_ = lean_ctor_get(v___x_572_, 1);
v_ngen_575_ = lean_ctor_get(v___x_572_, 2);
v_auxDeclNGen_576_ = lean_ctor_get(v___x_572_, 3);
v_traceState_577_ = lean_ctor_get(v___x_572_, 4);
v_cache_578_ = lean_ctor_get(v___x_572_, 5);
v_recordedDeps_579_ = lean_ctor_get(v___x_572_, 6);
v_messages_580_ = lean_ctor_get(v___x_572_, 7);
v_infoState_581_ = lean_ctor_get(v___x_572_, 8);
v_snapshotTasks_582_ = lean_ctor_get(v___x_572_, 9);
v_isSharedCheck_593_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_593_ == 0)
{
v___x_584_ = v___x_572_;
v_isShared_585_ = v_isSharedCheck_593_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_snapshotTasks_582_);
lean_inc(v_infoState_581_);
lean_inc(v_messages_580_);
lean_inc(v_recordedDeps_579_);
lean_inc(v_cache_578_);
lean_inc(v_traceState_577_);
lean_inc(v_auxDeclNGen_576_);
lean_inc(v_ngen_575_);
lean_inc(v_nextMacroScope_574_);
lean_inc(v_env_573_);
lean_dec(v___x_572_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_593_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_586_ = lean_box(0);
v___x_587_ = l_Lean_MessageLog_add(v___x_571_, v_messages_580_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 7, v___x_587_);
v___x_589_ = v___x_584_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_env_573_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_nextMacroScope_574_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_ngen_575_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v_auxDeclNGen_576_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v_traceState_577_);
lean_ctor_set(v_reuseFailAlloc_592_, 5, v_cache_578_);
lean_ctor_set(v_reuseFailAlloc_592_, 6, v_recordedDeps_579_);
lean_ctor_set(v_reuseFailAlloc_592_, 7, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_592_, 8, v_infoState_581_);
lean_ctor_set(v_reuseFailAlloc_592_, 9, v_snapshotTasks_582_);
v___x_589_ = v_reuseFailAlloc_592_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_st_ref_put(v___y_566_, v___x_589_);
v___x_591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_586_);
return v___x_591_;
}
}
}
v___jp_594_:
{
lean_object* v_fileName_603_; lean_object* v_fileMap_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v_a_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_620_; 
v_fileName_603_ = lean_ctor_get(v___y_599_, 0);
v_fileMap_604_ = lean_ctor_get(v___y_599_, 1);
v___x_605_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_549_);
v___x_606_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__7(v___x_605_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v_a_607_ = lean_ctor_get(v___x_606_, 0);
v_isSharedCheck_620_ = !lean_is_exclusive(v___x_606_);
if (v_isSharedCheck_620_ == 0)
{
v___x_609_ = v___x_606_;
v_isShared_610_ = v_isSharedCheck_620_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_a_607_);
lean_dec(v___x_606_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_620_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
lean_inc_ref_n(v_fileMap_604_, 2);
v___x_611_ = l_Lean_FileMap_toPosition(v_fileMap_604_, v___y_601_);
lean_dec(v___y_601_);
v___x_612_ = l_Lean_FileMap_toPosition(v_fileMap_604_, v___y_602_);
lean_dec(v___y_602_);
v___x_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
v___x_614_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___closed__0));
if (v___y_597_ == 0)
{
lean_del_object(v___x_609_);
lean_dec_ref(v___y_596_);
v___y_558_ = v___y_598_;
v___y_559_ = v_a_607_;
v___y_560_ = v_fileName_603_;
v___y_561_ = v___x_614_;
v___y_562_ = v___y_600_;
v___y_563_ = v___x_611_;
v___y_564_ = v___x_613_;
v_toCold_565_ = v___y_595_;
v___y_566_ = v___y_555_;
goto v___jp_557_;
}
else
{
uint8_t v___x_615_; 
lean_inc(v_a_607_);
v___x_615_ = l_Lean_MessageData_hasTag(v___y_596_, v_a_607_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; lean_object* v___x_618_; 
lean_dec_ref_known(v___x_613_, 1);
lean_dec_ref(v___x_611_);
lean_dec(v_a_607_);
v___x_616_ = lean_box(0);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v___x_616_);
v___x_618_ = v___x_609_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v___x_616_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
else
{
lean_del_object(v___x_609_);
v___y_558_ = v___y_598_;
v___y_559_ = v_a_607_;
v___y_560_ = v_fileName_603_;
v___y_561_ = v___x_614_;
v___y_562_ = v___y_600_;
v___y_563_ = v___x_611_;
v___y_564_ = v___x_613_;
v_toCold_565_ = v___y_595_;
v___y_566_ = v___y_555_;
goto v___jp_557_;
}
}
}
}
v___jp_621_:
{
lean_object* v___x_629_; 
v___x_629_ = l_Lean_Syntax_getTailPos_x3f(v___y_627_, v___y_625_);
lean_dec(v___y_627_);
if (!lean_is_scalar(v___x_629_))
{
lean_object* v_val_630_; 
v_val_630_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_val_630_);
lean_dec_ref_known(v___x_629_, 1);
v___y_595_ = v___y_623_;
v___y_596_ = v___y_624_;
v___y_597_ = v___y_622_;
v___y_598_ = v___y_625_;
v___y_599_ = v___y_623_;
v___y_600_ = v___y_626_;
v___y_601_ = v___y_628_;
v___y_602_ = v_val_630_;
goto v___jp_594_;
}
else
{
lean_inc(v___y_628_);
v___y_595_ = v___y_623_;
v___y_596_ = v___y_624_;
v___y_597_ = v___y_622_;
v___y_598_ = v___y_625_;
v___y_599_ = v___y_623_;
v___y_600_ = v___y_626_;
v___y_601_ = v___y_628_;
v___y_602_ = v___y_628_;
goto v___jp_594_;
}
}
v___jp_631_:
{
lean_object* v_toCold_634_; lean_object* v_ref_635_; uint8_t v_suppressElabErrors_636_; lean_object* v___x_637_; lean_object* v___f_638_; lean_object* v_ref_639_; lean_object* v___x_640_; 
v_toCold_634_ = lean_ctor_get(v___y_554_, 0);
v_ref_635_ = lean_ctor_get(v___y_554_, 2);
v_suppressElabErrors_636_ = lean_ctor_get_uint8(v___y_554_, sizeof(void*)*3 + 2);
v___x_637_ = lean_box(v_suppressElabErrors_636_);
v___f_638_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_638_, 0, v___x_637_);
v_ref_639_ = l_Lean_replaceRef(v_ref_548_, v_ref_635_);
v___x_640_ = l_Lean_Syntax_getPos_x3f(v_ref_639_, v___y_632_);
if (!lean_is_scalar(v___x_640_))
{
lean_object* v_val_642_; 
v_val_642_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_val_642_);
lean_dec_ref_known(v___x_640_, 1);
v___y_622_ = v_suppressElabErrors_636_;
v___y_623_ = v_toCold_634_;
v___y_624_ = v___f_638_;
v___y_625_ = v___y_632_;
v___y_626_ = v___y_633_;
v___y_627_ = v_ref_639_;
v___y_628_ = v_val_642_;
goto v___jp_621_;
}
else
{
lean_object* v___x_641_; 
v___x_641_ = lean_unsigned_to_nat(0u);
v___y_622_ = v_suppressElabErrors_636_;
v___y_623_ = v_toCold_634_;
v___y_624_ = v___f_638_;
v___y_625_ = v___y_632_;
v___y_626_ = v___y_633_;
v___y_627_ = v_ref_639_;
v___y_628_ = v___x_641_;
goto v___jp_621_;
}
}
v___jp_644_:
{
uint8_t v___x_646_; uint8_t v___x_647_; 
v___x_646_ = 1;
v___x_647_ = l_Lean_instBEqMessageSeverity_beq(v_severity_550_, v___x_646_);
if (v___x_647_ == 0)
{
v___y_632_ = v___y_645_;
v___y_633_ = v_severity_550_;
goto v___jp_631_;
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v___x_648_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_554_);
v___x_649_ = l_Lean_warningAsError;
v___x_650_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5_spec__8(v___x_648_, v___x_649_);
lean_dec_ref(v___x_648_);
if (v___x_650_ == 0)
{
v___y_632_ = v___y_645_;
v___y_633_ = v_severity_550_;
goto v___jp_631_;
}
else
{
v___y_632_ = v___y_645_;
v___y_633_ = v___x_643_;
goto v___jp_631_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_ref_655_, lean_object* v_msgData_656_, lean_object* v_severity_657_, lean_object* v_isSilent_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
uint8_t v_severity_boxed_664_; uint8_t v_isSilent_boxed_665_; lean_object* v_res_666_; 
v_severity_boxed_664_ = lean_unbox(v_severity_657_);
v_isSilent_boxed_665_ = lean_unbox(v_isSilent_658_);
v_res_666_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_655_, v_msgData_656_, v_severity_boxed_664_, v_isSilent_boxed_665_, v___y_659_, v___y_660_, v___y_661_, v___y_662_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
lean_dec(v___y_660_);
lean_dec_ref(v___y_659_);
lean_dec(v_ref_655_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(lean_object* v_msgData_667_, uint8_t v_severity_668_, uint8_t v_isSilent_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_ref_677_; lean_object* v___x_678_; 
v_ref_677_ = lean_ctor_get(v___y_674_, 2);
v___x_678_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_677_, v_msgData_667_, v_severity_668_, v_isSilent_669_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7___boxed(lean_object* v_msgData_679_, lean_object* v_severity_680_, lean_object* v_isSilent_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
uint8_t v_severity_boxed_689_; uint8_t v_isSilent_boxed_690_; lean_object* v_res_691_; 
v_severity_boxed_689_ = lean_unbox(v_severity_680_);
v_isSilent_boxed_690_ = lean_unbox(v_isSilent_681_);
v_res_691_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(v_msgData_679_, v_severity_boxed_689_, v_isSilent_boxed_690_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
lean_dec(v___y_687_);
lean_dec_ref(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
return v_res_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(lean_object* v_msgData_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_){
_start:
{
uint8_t v___x_700_; uint8_t v___x_701_; lean_object* v___x_702_; 
v___x_700_ = 2;
v___x_701_ = 0;
v___x_702_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3_spec__7(v_msgData_692_, v___x_700_, v___x_701_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3___boxed(lean_object* v_msgData_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
lean_object* v_res_711_; 
v_res_711_ = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(v_msgData_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(lean_object* v_ref_712_, lean_object* v_msgData_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
uint8_t v___x_721_; uint8_t v___x_722_; lean_object* v___x_723_; 
v___x_721_ = 2;
v___x_722_ = 0;
v___x_723_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_712_, v_msgData_713_, v___x_721_, v___x_722_, v___y_716_, v___y_717_, v___y_718_, v___y_719_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2___boxed(lean_object* v_ref_724_, lean_object* v_msgData_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(v_ref_724_, v_msgData_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
lean_dec(v___y_731_);
lean_dec_ref(v___y_730_);
lean_dec(v___y_729_);
lean_dec_ref(v___y_728_);
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v_ref_724_);
return v_res_733_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__0));
v___x_736_ = l_Lean_stringToMessageData(v___x_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(lean_object* v_ex_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
if (lean_ptr_tag(v_ex_737_) == 0)
{
lean_object* v_ref_748_; lean_object* v_msg_749_; lean_object* v___x_750_; 
v_ref_748_ = lean_ctor_get(v_ex_737_, 0);
lean_inc(v_ref_748_);
v_msg_749_ = lean_ctor_get(v_ex_737_, 1);
lean_inc_ref(v_msg_749_);
lean_dec_ref_known(v_ex_737_, 2);
v___x_750_ = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2(v_ref_748_, v_msg_749_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_);
lean_dec(v_ref_748_);
return v___x_750_;
}
else
{
lean_object* v_id_751_; uint8_t v___x_752_; 
v_id_751_ = lean_ctor_get(v_ex_737_, 0);
lean_inc(v_id_751_);
v___x_752_ = l_Lean_Elab_isAbortExceptionId(v_id_751_);
if (v___x_752_ == 0)
{
uint8_t v___x_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_778_; 
v___x_753_ = l_Lean_Exception_isInterrupt(v_ex_737_);
v_isSharedCheck_778_ = !lean_is_exclusive(v_ex_737_);
if (v_isSharedCheck_778_ == 0)
{
lean_object* v_unused_779_; lean_object* v_unused_780_; 
v_unused_779_ = lean_ctor_get(v_ex_737_, 1);
lean_dec(v_unused_779_);
v_unused_780_ = lean_ctor_get(v_ex_737_, 0);
lean_dec(v_unused_780_);
v___x_755_ = v_ex_737_;
v_isShared_756_ = v_isSharedCheck_778_;
goto v_resetjp_754_;
}
else
{
lean_dec(v_ex_737_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_778_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
if (v___x_753_ == 0)
{
lean_object* v_ref_757_; lean_object* v___x_758_; 
v_ref_757_ = lean_ctor_get(v___y_742_, 2);
v___x_758_ = l_Lean_InternalExceptionId_getName(v_id_751_);
lean_dec(v_id_751_);
if (lean_ptr_tag(v___x_758_) == 0)
{
lean_object* v_a_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
lean_del_object(v___x_755_);
v_a_759_ = lean_ctor_get(v___x_758_, 0);
lean_inc(v_a_759_);
lean_dec_ref_known(v___x_758_, 1);
v___x_760_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___closed__1);
v___x_761_ = l_Lean_MessageData_ofName(v_a_759_);
v___x_762_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_760_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v___x_763_ = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__3(v___x_762_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_);
return v___x_763_;
}
else
{
lean_object* v_a_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_777_; 
v_a_764_ = lean_ctor_get(v___x_758_, 0);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_758_);
if (v_isSharedCheck_777_ == 0)
{
v___x_766_ = v___x_758_;
v_isShared_767_ = v_isSharedCheck_777_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_a_764_);
lean_dec(v___x_758_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_777_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_772_; 
v___x_768_ = lean_io_error_to_string(v_a_764_);
v___x_769_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_769_, 0, v___x_768_);
v___x_770_ = l_Lean_MessageData_ofFormat(v___x_769_);
lean_inc(v_ref_757_);
if (v_isShared_756_ == 0)
{
lean_ctor_set_tag(v___x_755_, 0);
lean_ctor_set(v___x_755_, 1, v___x_770_);
lean_ctor_set(v___x_755_, 0, v_ref_757_);
v___x_772_ = v___x_755_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_ref_757_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v___x_770_);
v___x_772_ = v_reuseFailAlloc_776_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
lean_object* v___x_774_; 
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_772_);
v___x_774_ = v___x_766_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v___x_772_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
}
else
{
lean_del_object(v___x_755_);
lean_dec(v_id_751_);
goto v___jp_745_;
}
}
}
else
{
lean_dec_ref_known(v_ex_737_, 2);
lean_dec(v_id_751_);
goto v___jp_745_;
}
}
v___jp_745_:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = lean_box(0);
v___x_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
return v___x_747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1___boxed(lean_object* v_ex_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(v_ex_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant(lean_object* v_ctx_816_, lean_object* v_n_817_, lean_object* v_mv_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_){
_start:
{
lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v_a_833_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v_invariantAlts_885_; lean_object* v_termCtx_886_; lean_object* v_levelNames_887_; lean_object* v___x_888_; 
v_invariantAlts_885_ = lean_ctor_get(v_ctx_816_, 5);
lean_inc_ref(v_invariantAlts_885_);
v_termCtx_886_ = lean_ctor_get(v_ctx_816_, 6);
lean_inc_ref(v_termCtx_886_);
v_levelNames_887_ = lean_ctor_get(v_ctx_816_, 7);
lean_inc(v_levelNames_887_);
lean_dec_ref(v_ctx_816_);
v___x_888_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(v_invariantAlts_885_, v_n_817_);
lean_dec_ref(v_invariantAlts_885_);
if (lean_obj_tag(v___x_888_) == 1)
{
lean_object* v_val_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_959_; 
v_val_889_ = lean_ctor_get(v___x_888_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_959_ == 0)
{
v___x_891_ = v___x_888_;
v_isShared_892_ = v_isSharedCheck_959_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_val_889_);
lean_dec(v___x_888_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_959_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v_fst_894_; lean_object* v_snd_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___x_928_; uint8_t v___x_929_; 
v___x_928_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__3));
lean_inc(v_val_889_);
v___x_929_ = l_Lean_Syntax_isOfKind(v_val_889_, v___x_928_);
if (v___x_929_ == 0)
{
lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_930_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__5));
lean_inc(v_val_889_);
v___x_931_ = l_Lean_Syntax_isOfKind(v_val_889_, v___x_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_934_; 
lean_dec(v_val_889_);
lean_dec(v_levelNames_887_);
lean_dec_ref(v_termCtx_886_);
lean_dec(v_mv_818_);
v___x_932_ = lean_box(v___x_931_);
if (v_isShared_892_ == 0)
{
lean_ctor_set_tag(v___x_891_, 0);
lean_ctor_set(v___x_891_, 0, v___x_932_);
v___x_934_ = v___x_891_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_932_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
else
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_936_ = lean_unsigned_to_nat(1u);
v___x_937_ = l_Lean_Syntax_getArg(v_val_889_, v___x_936_);
v___x_938_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__7));
lean_inc(v___x_937_);
v___x_939_ = l_Lean_Syntax_isOfKind(v___x_937_, v___x_938_);
if (v___x_939_ == 0)
{
lean_object* v___x_940_; lean_object* v___x_942_; 
lean_dec(v___x_937_);
lean_dec(v_val_889_);
lean_dec(v_levelNames_887_);
lean_dec_ref(v_termCtx_886_);
lean_dec(v_mv_818_);
v___x_940_ = lean_box(v___x_939_);
if (v_isShared_892_ == 0)
{
lean_ctor_set_tag(v___x_891_, 0);
lean_ctor_set(v___x_891_, 0, v___x_940_);
v___x_942_ = v___x_891_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v___x_940_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
}
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v_rhs_946_; lean_object* v_names_947_; 
lean_del_object(v___x_891_);
v___x_944_ = l_Lean_Syntax_getArg(v___x_937_, v___x_936_);
lean_dec(v___x_937_);
v___x_945_ = lean_unsigned_to_nat(3u);
v_rhs_946_ = l_Lean_Syntax_getArg(v_val_889_, v___x_945_);
v_names_947_ = l_Lean_Syntax_getArgs(v___x_944_);
lean_dec(v___x_944_);
v_fst_894_ = v_names_947_;
v_snd_895_ = v_rhs_946_;
v___y_896_ = v_a_819_;
v___y_897_ = v_a_820_;
v___y_898_ = v_a_821_;
v___y_899_ = v_a_822_;
v___y_900_ = v_a_823_;
v___y_901_ = v_a_824_;
goto v___jp_893_;
}
}
}
else
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v___x_948_ = lean_unsigned_to_nat(0u);
v___x_949_ = l_Lean_Syntax_getArg(v_val_889_, v___x_948_);
v___x_950_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__9));
v___x_951_ = l_Lean_Syntax_isOfKind(v___x_949_, v___x_950_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; lean_object* v___x_954_; 
lean_dec(v_val_889_);
lean_dec(v_levelNames_887_);
lean_dec_ref(v_termCtx_886_);
lean_dec(v_mv_818_);
v___x_952_ = lean_box(v___x_951_);
if (v_isShared_892_ == 0)
{
lean_ctor_set_tag(v___x_891_, 0);
lean_ctor_set(v___x_891_, 0, v___x_952_);
v___x_954_ = v___x_891_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_952_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
else
{
lean_object* v___x_956_; lean_object* v_rhs_957_; lean_object* v___x_958_; 
lean_del_object(v___x_891_);
v___x_956_ = lean_unsigned_to_nat(1u);
v_rhs_957_ = l_Lean_Syntax_getArg(v_val_889_, v___x_956_);
v___x_958_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10));
v_fst_894_ = v___x_958_;
v_snd_895_ = v_rhs_957_;
v___y_896_ = v_a_819_;
v___y_897_ = v_a_820_;
v___y_898_ = v_a_821_;
v___y_899_ = v_a_822_;
v___y_900_ = v_a_823_;
v___y_901_ = v_a_824_;
goto v___jp_893_;
}
}
v___jp_893_:
{
lean_object* v___x_902_; uint8_t v_transparency_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v_elabRhs_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v___x_911_; uint8_t v___x_912_; 
v___x_902_ = l_Lean_Meta_Context_config(v___y_898_);
v_transparency_903_ = lean_ctor_get_uint8(v___x_902_, 9);
lean_dec_ref(v___x_902_);
v___x_904_ = lean_unsigned_to_nat(1u);
v___x_905_ = l_Lean_Syntax_getArg(v_val_889_, v___x_904_);
lean_dec(v_val_889_);
lean_inc(v_mv_818_);
v_elabRhs_906_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__1___boxed), 11, 4);
lean_closure_set(v_elabRhs_906_, 0, v___x_905_);
lean_closure_set(v_elabRhs_906_, 1, v_mv_818_);
lean_closure_set(v_elabRhs_906_, 2, v_fst_894_);
lean_closure_set(v_elabRhs_906_, 3, v_snd_895_);
v___x_907_ = lean_box(1);
v___x_908_ = lean_box(0);
v___x_909_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_910_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_910_, 0, v_levelNames_887_);
lean_ctor_set(v___x_910_, 1, v___x_907_);
lean_ctor_set(v___x_910_, 2, v___x_908_);
lean_ctor_set(v___x_910_, 3, v___x_908_);
lean_ctor_set(v___x_910_, 4, v___x_908_);
lean_ctor_set(v___x_910_, 5, v___x_907_);
lean_ctor_set(v___x_910_, 6, v___x_908_);
lean_ctor_set(v___x_910_, 7, v___x_907_);
lean_ctor_set(v___x_910_, 8, v___x_909_);
v___x_911_ = 1;
v___x_912_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_903_, v___x_911_);
if (v___x_912_ == 0)
{
lean_object* v_keyedConfig_913_; uint8_t v_trackZetaDelta_914_; lean_object* v_zetaDeltaSet_915_; lean_object* v_lctx_916_; lean_object* v_localInstances_917_; lean_object* v_defEqCtx_x3f_918_; lean_object* v_synthPendingDepth_919_; lean_object* v_customCanUnfoldPredicate_x3f_920_; uint8_t v_univApprox_921_; uint8_t v_inTypeClassResolution_922_; uint8_t v_cacheInferType_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; 
v_keyedConfig_913_ = lean_ctor_get(v___y_898_, 0);
v_trackZetaDelta_914_ = lean_ctor_get_uint8(v___y_898_, sizeof(void*)*7);
v_zetaDeltaSet_915_ = lean_ctor_get(v___y_898_, 1);
v_lctx_916_ = lean_ctor_get(v___y_898_, 2);
v_localInstances_917_ = lean_ctor_get(v___y_898_, 3);
v_defEqCtx_x3f_918_ = lean_ctor_get(v___y_898_, 4);
v_synthPendingDepth_919_ = lean_ctor_get(v___y_898_, 5);
v_customCanUnfoldPredicate_x3f_920_ = lean_ctor_get(v___y_898_, 6);
v_univApprox_921_ = lean_ctor_get_uint8(v___y_898_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_922_ = lean_ctor_get_uint8(v___y_898_, sizeof(void*)*7 + 2);
v_cacheInferType_923_ = lean_ctor_get_uint8(v___y_898_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_913_);
v___x_924_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_911_, v_keyedConfig_913_);
lean_inc(v_customCanUnfoldPredicate_x3f_920_);
lean_inc(v_synthPendingDepth_919_);
lean_inc(v_defEqCtx_x3f_918_);
lean_inc_ref(v_localInstances_917_);
lean_inc_ref(v_lctx_916_);
lean_inc(v_zetaDeltaSet_915_);
v___x_925_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_925_, 0, v___x_924_);
lean_ctor_set(v___x_925_, 1, v_zetaDeltaSet_915_);
lean_ctor_set(v___x_925_, 2, v_lctx_916_);
lean_ctor_set(v___x_925_, 3, v_localInstances_917_);
lean_ctor_set(v___x_925_, 4, v_defEqCtx_x3f_918_);
lean_ctor_set(v___x_925_, 5, v_synthPendingDepth_919_);
lean_ctor_set(v___x_925_, 6, v_customCanUnfoldPredicate_x3f_920_);
lean_ctor_set_uint8(v___x_925_, sizeof(void*)*7, v_trackZetaDelta_914_);
lean_ctor_set_uint8(v___x_925_, sizeof(void*)*7 + 1, v_univApprox_921_);
lean_ctor_set_uint8(v___x_925_, sizeof(void*)*7 + 2, v_inTypeClassResolution_922_);
lean_ctor_set_uint8(v___x_925_, sizeof(void*)*7 + 3, v_cacheInferType_923_);
v___x_926_ = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(v_elabRhs_906_, v_termCtx_886_, v___x_910_, v___y_896_, v___y_897_, v___x_925_, v___y_899_, v___y_900_, v___y_901_);
lean_dec_ref_known(v___x_925_, 7);
v___y_857_ = v___y_898_;
v___y_858_ = v___y_897_;
v___y_859_ = v___y_900_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_901_;
v___y_862_ = v___y_899_;
v___y_863_ = v___x_926_;
goto v___jp_856_;
}
else
{
lean_object* v___x_927_; 
v___x_927_ = l_Lean_Elab_Tactic_VCGen_elabInvariant___lam__2(v_elabRhs_906_, v_termCtx_886_, v___x_910_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
v___y_857_ = v___y_898_;
v___y_858_ = v___y_897_;
v___y_859_ = v___y_900_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_901_;
v___y_862_ = v___y_899_;
v___y_863_ = v___x_927_;
goto v___jp_856_;
}
}
}
}
else
{
uint8_t v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
lean_dec(v___x_888_);
lean_dec(v_levelNames_887_);
lean_dec_ref(v_termCtx_886_);
lean_dec(v_mv_818_);
v___x_960_ = 0;
v___x_961_ = lean_box(v___x_960_);
v___x_962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_962_, 0, v___x_961_);
return v___x_962_;
}
v___jp_826_:
{
uint8_t v___x_834_; 
v___x_834_ = l_Lean_Exception_isInterrupt(v_a_833_);
if (v___x_834_ == 0)
{
uint8_t v___x_835_; 
lean_inc_ref(v_a_833_);
v___x_835_ = l_Lean_Exception_isRuntime(v_a_833_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
v___x_836_ = l_Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1(v_a_833_, v___y_830_, v___y_828_, v___y_827_, v___y_832_, v___y_829_, v___y_831_);
if (lean_ptr_tag(v___x_836_) == 0)
{
lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_844_; 
v_isSharedCheck_844_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; 
v_unused_845_ = lean_ctor_get(v___x_836_, 0);
lean_dec(v_unused_845_);
v___x_838_ = v___x_836_;
v_isShared_839_ = v_isSharedCheck_844_;
goto v_resetjp_837_;
}
else
{
lean_dec(v___x_836_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_844_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v___x_842_; 
v___x_840_ = lean_box(v___x_835_);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 0, v___x_840_);
v___x_842_ = v___x_838_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_840_);
v___x_842_ = v_reuseFailAlloc_843_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
return v___x_842_;
}
}
}
else
{
lean_object* v_a_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_853_; 
v_a_846_ = lean_ctor_get(v___x_836_, 0);
v_isSharedCheck_853_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_853_ == 0)
{
v___x_848_ = v___x_836_;
v_isShared_849_ = v_isSharedCheck_853_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_a_846_);
lean_dec(v___x_836_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_853_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___x_851_; 
if (v_isShared_849_ == 0)
{
v___x_851_ = v___x_848_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v_a_846_);
v___x_851_ = v_reuseFailAlloc_852_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
return v___x_851_;
}
}
}
}
else
{
lean_object* v___x_854_; 
v___x_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_854_, 0, v_a_833_);
return v___x_854_;
}
}
else
{
lean_object* v___x_855_; 
v___x_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_855_, 0, v_a_833_);
return v___x_855_;
}
}
v___jp_856_:
{
if (lean_ptr_tag(v___y_863_) == 0)
{
lean_object* v_a_864_; lean_object* v___x_865_; lean_object* v_a_866_; lean_object* v___x_867_; 
v_a_864_ = lean_ctor_get(v___y_863_, 0);
lean_inc(v_a_864_);
lean_dec_ref_known(v___y_863_, 1);
v___x_865_ = l_Lean_instantiateMVars___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__2___redArg(v_a_864_, v___y_862_);
v_a_866_ = lean_ctor_get(v___x_865_, 0);
lean_inc(v_a_866_);
lean_dec_ref(v___x_865_);
v___x_867_ = l_Lean_Meta_Sym_unfoldReducible(v_a_866_, v___y_857_, v___y_862_, v___y_859_, v___y_861_);
if (lean_ptr_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; lean_object* v___x_869_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v___x_869_ = l_Lean_Meta_Sym_shareCommon(v_a_868_, v___y_860_, v___y_858_, v___y_857_, v___y_862_, v___y_859_, v___y_861_);
if (lean_ptr_tag(v___x_869_) == 0)
{
lean_object* v_a_870_; lean_object* v___x_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_880_; 
v_a_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc(v_a_870_);
lean_dec_ref_known(v___x_869_, 1);
v___x_871_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(v_mv_818_, v_a_870_, v___y_862_);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_871_);
if (v_isSharedCheck_880_ == 0)
{
lean_object* v_unused_881_; 
v_unused_881_ = lean_ctor_get(v___x_871_, 0);
lean_dec(v_unused_881_);
v___x_873_ = v___x_871_;
v_isShared_874_ = v_isSharedCheck_880_;
goto v_resetjp_872_;
}
else
{
lean_dec(v___x_871_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_880_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
uint8_t v___x_875_; lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_875_ = 1;
v___x_876_ = lean_box(v___x_875_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 0, v___x_876_);
v___x_878_ = v___x_873_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v___x_876_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
return v___x_878_;
}
}
}
else
{
lean_object* v_a_882_; 
lean_dec(v_mv_818_);
v_a_882_ = lean_ctor_get(v___x_869_, 0);
lean_inc(v_a_882_);
lean_dec_ref_known(v___x_869_, 1);
v___y_827_ = v___y_857_;
v___y_828_ = v___y_858_;
v___y_829_ = v___y_859_;
v___y_830_ = v___y_860_;
v___y_831_ = v___y_861_;
v___y_832_ = v___y_862_;
v_a_833_ = v_a_882_;
goto v___jp_826_;
}
}
else
{
lean_object* v_a_883_; 
lean_dec(v_mv_818_);
v_a_883_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_883_);
lean_dec_ref_known(v___x_867_, 1);
v___y_827_ = v___y_857_;
v___y_828_ = v___y_858_;
v___y_829_ = v___y_859_;
v___y_830_ = v___y_860_;
v___y_831_ = v___y_861_;
v___y_832_ = v___y_862_;
v_a_833_ = v_a_883_;
goto v___jp_826_;
}
}
else
{
lean_object* v_a_884_; 
lean_dec(v_mv_818_);
v_a_884_ = lean_ctor_get(v___y_863_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___y_863_, 1);
v___y_827_ = v___y_857_;
v___y_828_ = v___y_858_;
v___y_829_ = v___y_859_;
v___y_830_ = v___y_860_;
v___y_831_ = v___y_861_;
v___y_832_ = v___y_862_;
v_a_833_ = v_a_884_;
goto v___jp_826_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_elabInvariant___boxed(lean_object* v_ctx_963_, lean_object* v_n_964_, lean_object* v_mv_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Lean_Elab_Tactic_VCGen_elabInvariant(v_ctx_963_, v_n_964_, v_mv_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_);
lean_dec(v_a_971_);
lean_dec_ref(v_a_970_);
lean_dec(v_a_969_);
lean_dec_ref(v_a_968_);
lean_dec(v_a_967_);
lean_dec_ref(v_a_966_);
lean_dec(v_n_964_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0(lean_object* v_00_u03b2_974_, lean_object* v_m_975_, lean_object* v_a_976_){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___redArg(v_m_975_, v_a_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0___boxed(lean_object* v_00_u03b2_978_, lean_object* v_m_979_, lean_object* v_a_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0(v_00_u03b2_978_, v_m_979_, v_a_980_);
lean_dec(v_a_980_);
lean_dec_ref(v_m_979_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3(lean_object* v_mvarId_982_, lean_object* v_val_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___redArg(v_mvarId_982_, v_val_983_, v___y_987_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3___boxed(lean_object* v_mvarId_992_, lean_object* v_val_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3(v_mvarId_992_, v_val_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0(lean_object* v_00_u03b2_1002_, lean_object* v_a_1003_, lean_object* v_x_1004_){
_start:
{
lean_object* v___x_1005_; 
v___x_1005_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___redArg(v_a_1003_, v_x_1004_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1006_, lean_object* v_a_1007_, lean_object* v_x_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__0_spec__0(v_00_u03b2_1006_, v_a_1007_, v_x_1008_);
lean_dec(v_x_1008_);
lean_dec(v_a_1007_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6(lean_object* v_00_u03b2_1010_, lean_object* v_x_1011_, lean_object* v_x_1012_, lean_object* v_x_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6___redArg(v_x_1011_, v_x_1012_, v_x_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5(lean_object* v_ref_1015_, lean_object* v_msgData_1016_, uint8_t v_severity_1017_, uint8_t v_isSilent_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___redArg(v_ref_1015_, v_msgData_1016_, v_severity_1017_, v_isSilent_1018_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5___boxed(lean_object* v_ref_1027_, lean_object* v_msgData_1028_, lean_object* v_severity_1029_, lean_object* v_isSilent_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
uint8_t v_severity_boxed_1038_; uint8_t v_isSilent_boxed_1039_; lean_object* v_res_1040_; 
v_severity_boxed_1038_ = lean_unbox(v_severity_1029_);
v_isSilent_boxed_1039_ = lean_unbox(v_isSilent_1030_);
v_res_1040_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__1_spec__2_spec__5(v_ref_1027_, v_msgData_1028_, v_severity_boxed_1038_, v_isSilent_boxed_1039_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v_ref_1027_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_1041_, lean_object* v_x_1042_, size_t v_x_1043_, size_t v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
lean_object* v___x_1047_; 
v___x_1047_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___redArg(v_x_1042_, v_x_1043_, v_x_1044_, v_x_1045_, v_x_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_1048_, lean_object* v_x_1049_, lean_object* v_x_1050_, lean_object* v_x_1051_, lean_object* v_x_1052_, lean_object* v_x_1053_){
_start:
{
size_t v_x_18998__boxed_1054_; size_t v_x_18999__boxed_1055_; lean_object* v_res_1056_; 
v_x_18998__boxed_1054_ = lean_unbox_usize(v_x_1050_);
lean_dec(v_x_1050_);
v_x_18999__boxed_1055_ = lean_unbox_usize(v_x_1051_);
lean_dec(v_x_1051_);
v_res_1056_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10(v_00_u03b2_1048_, v_x_1049_, v_x_18998__boxed_1054_, v_x_18999__boxed_1055_, v_x_1052_, v_x_1053_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13(lean_object* v_00_u03b2_1057_, lean_object* v_n_1058_, lean_object* v_k_1059_, lean_object* v_v_1060_){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13___redArg(v_n_1058_, v_k_1059_, v_v_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14(lean_object* v_00_u03b2_1062_, size_t v_depth_1063_, lean_object* v_keys_1064_, lean_object* v_vals_1065_, lean_object* v_heq_1066_, lean_object* v_i_1067_, lean_object* v_entries_1068_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___redArg(v_depth_1063_, v_keys_1064_, v_vals_1065_, v_i_1067_, v_entries_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14___boxed(lean_object* v_00_u03b2_1070_, lean_object* v_depth_1071_, lean_object* v_keys_1072_, lean_object* v_vals_1073_, lean_object* v_heq_1074_, lean_object* v_i_1075_, lean_object* v_entries_1076_){
_start:
{
size_t v_depth_boxed_1077_; lean_object* v_res_1078_; 
v_depth_boxed_1077_ = lean_unbox_usize(v_depth_1071_);
lean_dec(v_depth_1071_);
v_res_1078_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__14(v_00_u03b2_1070_, v_depth_boxed_1077_, v_keys_1072_, v_vals_1073_, v_heq_1074_, v_i_1075_, v_entries_1076_);
lean_dec_ref(v_vals_1073_);
lean_dec_ref(v_keys_1072_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14(lean_object* v_00_u03b2_1079_, lean_object* v_x_1080_, lean_object* v_x_1081_, lean_object* v_x_1082_, lean_object* v_x_1083_){
_start:
{
lean_object* v___x_1084_; 
v___x_1084_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_VCGen_elabInvariant_spec__3_spec__6_spec__10_spec__13_spec__14___redArg(v_x_1080_, v_x_1081_, v_x_1082_, v_x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(lean_object* v___x_1085_, lean_object* v_as_x27_1086_, lean_object* v_b_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
if (!lean_is_scalar(v_as_x27_1086_))
{
lean_object* v_head_1098_; lean_object* v_tail_1099_; lean_object* v___x_1100_; 
v_head_1098_ = lean_ctor_get(v_as_x27_1086_, 0);
v_tail_1099_ = lean_ctor_get(v_as_x27_1086_, 1);
lean_inc(v_head_1098_);
v___x_1100_ = l_Lean_MVarId_getType(v_head_1098_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
if (lean_ptr_tag(v___x_1100_) == 0)
{
lean_object* v_a_1101_; uint8_t v___x_1102_; 
v_a_1101_ = lean_ctor_get(v___x_1100_, 0);
lean_inc(v_a_1101_);
lean_dec_ref_known(v___x_1100_, 1);
v___x_1102_ = l_Lean_Elab_Tactic_Do_SpecAttr_isSpecInvariantType(v___x_1085_, v_a_1101_);
lean_dec(v_a_1101_);
if (v___x_1102_ == 0)
{
lean_object* v___x_1103_; 
lean_inc(v_head_1098_);
v___x_1103_ = lean_array_push(v_b_1087_, v_head_1098_);
v_as_x27_1086_ = v_tail_1099_;
v_b_1087_ = v___x_1103_;
goto _start;
}
else
{
lean_object* v___x_1105_; lean_object* v_invariants_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v_specBackwardRuleCache_1111_; lean_object* v_wpSplitBackwardRuleCache_1112_; lean_object* v_assertionSplitBackwardRuleCache_1113_; lean_object* v_latticeBackwardRuleCache_1114_; lean_object* v_frameBackwardRuleCache_1115_; lean_object* v_rintroBackwardRuleCache_1116_; lean_object* v_frameDB_1117_; lean_object* v_invariants_1118_; lean_object* v_vcs_1119_; lean_object* v_simpState_1120_; lean_object* v_fuel_1121_; lean_object* v_pendingJoinPoints_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1154_; 
v___x_1105_ = lean_st_ref_get(v___y_1089_);
v_invariants_1106_ = lean_ctor_get(v___x_1105_, 7);
lean_inc_ref(v_invariants_1106_);
lean_dec(v___x_1105_);
v___x_1107_ = lean_array_get_size(v_invariants_1106_);
lean_dec_ref(v_invariants_1106_);
v___x_1108_ = lean_unsigned_to_nat(1u);
v___x_1109_ = lean_nat_add(v___x_1107_, v___x_1108_);
v___x_1110_ = lean_st_ref_take(v___y_1089_);
v_specBackwardRuleCache_1111_ = lean_ctor_get(v___x_1110_, 0);
v_wpSplitBackwardRuleCache_1112_ = lean_ctor_get(v___x_1110_, 1);
v_assertionSplitBackwardRuleCache_1113_ = lean_ctor_get(v___x_1110_, 2);
v_latticeBackwardRuleCache_1114_ = lean_ctor_get(v___x_1110_, 3);
v_frameBackwardRuleCache_1115_ = lean_ctor_get(v___x_1110_, 4);
v_rintroBackwardRuleCache_1116_ = lean_ctor_get(v___x_1110_, 5);
v_frameDB_1117_ = lean_ctor_get(v___x_1110_, 6);
v_invariants_1118_ = lean_ctor_get(v___x_1110_, 7);
v_vcs_1119_ = lean_ctor_get(v___x_1110_, 8);
v_simpState_1120_ = lean_ctor_get(v___x_1110_, 9);
v_fuel_1121_ = lean_ctor_get(v___x_1110_, 10);
v_pendingJoinPoints_1122_ = lean_ctor_get(v___x_1110_, 11);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1110_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1124_ = v___x_1110_;
v_isShared_1125_ = v_isSharedCheck_1154_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_pendingJoinPoints_1122_);
lean_inc(v_fuel_1121_);
lean_inc(v_simpState_1120_);
lean_inc(v_vcs_1119_);
lean_inc(v_invariants_1118_);
lean_inc(v_frameDB_1117_);
lean_inc(v_rintroBackwardRuleCache_1116_);
lean_inc(v_frameBackwardRuleCache_1115_);
lean_inc(v_latticeBackwardRuleCache_1114_);
lean_inc(v_assertionSplitBackwardRuleCache_1113_);
lean_inc(v_wpSplitBackwardRuleCache_1112_);
lean_inc(v_specBackwardRuleCache_1111_);
lean_dec(v___x_1110_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1154_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v___x_1128_; 
lean_inc(v_head_1098_);
v___x_1126_ = lean_array_push(v_invariants_1118_, v_head_1098_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 7, v___x_1126_);
v___x_1128_ = v___x_1124_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_specBackwardRuleCache_1111_);
lean_ctor_set(v_reuseFailAlloc_1153_, 1, v_wpSplitBackwardRuleCache_1112_);
lean_ctor_set(v_reuseFailAlloc_1153_, 2, v_assertionSplitBackwardRuleCache_1113_);
lean_ctor_set(v_reuseFailAlloc_1153_, 3, v_latticeBackwardRuleCache_1114_);
lean_ctor_set(v_reuseFailAlloc_1153_, 4, v_frameBackwardRuleCache_1115_);
lean_ctor_set(v_reuseFailAlloc_1153_, 5, v_rintroBackwardRuleCache_1116_);
lean_ctor_set(v_reuseFailAlloc_1153_, 6, v_frameDB_1117_);
lean_ctor_set(v_reuseFailAlloc_1153_, 7, v___x_1126_);
lean_ctor_set(v_reuseFailAlloc_1153_, 8, v_vcs_1119_);
lean_ctor_set(v_reuseFailAlloc_1153_, 9, v_simpState_1120_);
lean_ctor_set(v_reuseFailAlloc_1153_, 10, v_fuel_1121_);
lean_ctor_set(v_reuseFailAlloc_1153_, 11, v_pendingJoinPoints_1122_);
v___x_1128_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = lean_st_ref_put(v___y_1089_, v___x_1128_);
lean_inc(v_head_1098_);
lean_inc_ref(v___y_1088_);
v___x_1130_ = l_Lean_Elab_Tactic_VCGen_elabInvariant(v___y_1088_, v___x_1109_, v_head_1098_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
lean_dec(v___x_1109_);
if (lean_ptr_tag(v___x_1130_) == 0)
{
lean_object* v_a_1131_; uint8_t v___x_1132_; 
v_a_1131_ = lean_ctor_get(v___x_1130_, 0);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___x_1130_, 1);
v___x_1132_ = lean_unbox(v_a_1131_);
lean_dec(v_a_1131_);
if (v___x_1132_ == 0)
{
uint8_t v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = 2;
lean_inc(v_head_1098_);
v___x_1134_ = l_Lean_MVarId_setKind___redArg(v_head_1098_, v___x_1133_, v___y_1093_);
if (lean_ptr_tag(v___x_1134_) == 0)
{
lean_dec_ref_known(v___x_1134_, 1);
v_as_x27_1086_ = v_tail_1099_;
goto _start;
}
else
{
lean_object* v_a_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1143_; 
lean_dec_ref(v_b_1087_);
v_a_1136_ = lean_ctor_get(v___x_1134_, 0);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___x_1134_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1138_ = v___x_1134_;
v_isShared_1139_ = v_isSharedCheck_1143_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_a_1136_);
lean_dec(v___x_1134_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1143_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___x_1141_; 
if (v_isShared_1139_ == 0)
{
v___x_1141_ = v___x_1138_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v_a_1136_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
return v___x_1141_;
}
}
}
}
else
{
v_as_x27_1086_ = v_tail_1099_;
goto _start;
}
}
else
{
lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1152_; 
lean_dec_ref(v_b_1087_);
v_a_1145_ = lean_ctor_get(v___x_1130_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1130_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1147_ = v___x_1130_;
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_dec(v___x_1130_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1150_; 
if (v_isShared_1148_ == 0)
{
v___x_1150_ = v___x_1147_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_a_1145_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1162_; 
lean_dec_ref(v_b_1087_);
v_a_1155_ = lean_ctor_get(v___x_1100_, 0);
v_isSharedCheck_1162_ = !lean_is_exclusive(v___x_1100_);
if (v_isSharedCheck_1162_ == 0)
{
v___x_1157_ = v___x_1100_;
v_isShared_1158_ = v_isSharedCheck_1162_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_a_1155_);
lean_dec(v___x_1100_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1162_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1160_; 
if (v_isShared_1158_ == 0)
{
v___x_1160_ = v___x_1157_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v_a_1155_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
}
}
else
{
lean_object* v___x_1097_; 
v___x_1097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1097_, 0, v_b_1087_);
return v___x_1097_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg___boxed(lean_object* v___x_1163_, lean_object* v_as_x27_1164_, lean_object* v_b_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(v___x_1163_, v_as_x27_1164_, v_b_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
lean_dec(v___y_1171_);
lean_dec_ref(v___y_1170_);
lean_dec(v___y_1169_);
lean_dec_ref(v___y_1168_);
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v_as_x27_1164_);
lean_dec_ref(v___x_1163_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(lean_object* v_subgoals_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v___x_1191_; lean_object* v_env_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1191_ = lean_st_ref_get(v_a_1189_);
v_env_1192_ = lean_ctor_get(v___x_1191_, 0);
lean_inc_ref(v_env_1192_);
lean_dec(v___x_1191_);
v___x_1193_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0));
v___x_1194_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(v_env_1192_, v_subgoals_1178_, v___x_1193_, v_a_1179_, v_a_1180_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_);
lean_dec_ref(v_env_1192_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___boxed(lean_object* v_subgoals_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_){
_start:
{
lean_object* v_res_1208_; 
v_res_1208_ = l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(v_subgoals_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
lean_dec(v_a_1206_);
lean_dec_ref(v_a_1205_);
lean_dec(v_a_1204_);
lean_dec_ref(v_a_1203_);
lean_dec(v_a_1202_);
lean_dec_ref(v_a_1201_);
lean_dec(v_a_1200_);
lean_dec_ref(v_a_1199_);
lean_dec(v_a_1198_);
lean_dec(v_a_1197_);
lean_dec_ref(v_a_1196_);
lean_dec(v_subgoals_1195_);
return v_res_1208_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0(lean_object* v___x_1209_, lean_object* v_as_1210_, lean_object* v_as_x27_1211_, lean_object* v_b_1212_, lean_object* v_a_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___redArg(v___x_1209_, v_as_x27_1211_, v_b_1212_, v___y_1214_, v___y_1215_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0___boxed(lean_object** _args){
lean_object* v___x_1227_ = _args[0];
lean_object* v_as_1228_ = _args[1];
lean_object* v_as_x27_1229_ = _args[2];
lean_object* v_b_1230_ = _args[3];
lean_object* v_a_1231_ = _args[4];
lean_object* v___y_1232_ = _args[5];
lean_object* v___y_1233_ = _args[6];
lean_object* v___y_1234_ = _args[7];
lean_object* v___y_1235_ = _args[8];
lean_object* v___y_1236_ = _args[9];
lean_object* v___y_1237_ = _args[10];
lean_object* v___y_1238_ = _args[11];
lean_object* v___y_1239_ = _args[12];
lean_object* v___y_1240_ = _args[13];
lean_object* v___y_1241_ = _args[14];
lean_object* v___y_1242_ = _args[15];
lean_object* v___y_1243_ = _args[16];
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l_List_forIn_x27_loop___at___00__private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals_spec__0(v___x_1227_, v_as_1228_, v_as_x27_1229_, v_b_1230_, v_a_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v_as_x27_1229_);
lean_dec(v_as_1228_);
lean_dec_ref(v___x_1227_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_emitVC(lean_object* v_scope_1246_, lean_object* v_goal_1247_, lean_object* v_reason_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v_goal_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v_goal_1356_; lean_object* v_toGoalState_1357_; lean_object* v_mvarId_1358_; lean_object* v___y_1359_; lean_object* v___y_1360_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; lean_object* v___y_1369_; lean_object* v_toGoalState_1391_; lean_object* v_mvarId_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1444_; 
v_toGoalState_1391_ = lean_ctor_get(v_goal_1247_, 0);
v_mvarId_1392_ = lean_ctor_get(v_goal_1247_, 1);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_goal_1247_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1394_ = v_goal_1247_;
v_isShared_1395_ = v_isSharedCheck_1444_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_mvarId_1392_);
lean_inc(v_toGoalState_1391_);
lean_dec(v_goal_1247_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1444_;
goto v_resetjp_1393_;
}
v___jp_1261_:
{
lean_object* v___x_1274_; 
v___x_1274_ = l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(v_goal_1262_, v___y_1263_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
if (lean_ptr_tag(v___x_1274_) == 0)
{
lean_object* v_a_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1346_; 
v_a_1275_ = lean_ctor_get(v___x_1274_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1274_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1277_ = v___x_1274_;
v_isShared_1278_ = v_isSharedCheck_1346_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_a_1275_);
lean_dec(v___x_1274_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1346_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v_toGoalState_1279_; uint8_t v_inconsistent_1280_; 
v_toGoalState_1279_ = lean_ctor_get(v_a_1275_, 0);
lean_inc_ref(v_toGoalState_1279_);
v_inconsistent_1280_ = lean_ctor_get_uint8(v_toGoalState_1279_, sizeof(void*)*22 + 8);
if (v_inconsistent_1280_ == 0)
{
lean_object* v_mvarId_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1340_; 
lean_del_object(v___x_1277_);
v_mvarId_1281_ = lean_ctor_get(v_a_1275_, 1);
v_isSharedCheck_1340_ = !lean_is_exclusive(v_a_1275_);
if (v_isSharedCheck_1340_ == 0)
{
lean_object* v_unused_1341_; 
v_unused_1341_ = lean_ctor_get(v_a_1275_, 0);
lean_dec(v_unused_1341_);
v___x_1283_ = v_a_1275_;
v_isShared_1284_ = v_isSharedCheck_1340_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_mvarId_1281_);
lean_dec(v_a_1275_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1340_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Lean_Elab_Tactic_VCGen_cleanupVC(v_mvarId_1281_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1331_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1288_ = v___x_1285_;
v_isShared_1289_ = v_isSharedCheck_1331_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1285_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1331_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
if (lean_obj_tag(v_a_1286_) == 1)
{
lean_object* v_val_1290_; uint8_t v___x_1291_; lean_object* v___x_1292_; 
lean_del_object(v___x_1288_);
v_val_1290_ = lean_ctor_get(v_a_1286_, 0);
lean_inc_n(v_val_1290_, 2);
lean_dec_ref_known(v_a_1286_, 1);
v___x_1291_ = 2;
v___x_1292_ = l_Lean_MVarId_setKind___redArg(v_val_1290_, v___x_1291_, v___y_1271_);
if (lean_ptr_tag(v___x_1292_) == 0)
{
lean_object* v___x_1294_; uint8_t v_isShared_1295_; uint8_t v_isSharedCheck_1325_; 
v_isSharedCheck_1325_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1325_ == 0)
{
lean_object* v_unused_1326_; 
v_unused_1326_ = lean_ctor_get(v___x_1292_, 0);
lean_dec(v_unused_1326_);
v___x_1294_ = v___x_1292_;
v_isShared_1295_ = v_isSharedCheck_1325_;
goto v_resetjp_1293_;
}
else
{
lean_dec(v___x_1292_);
v___x_1294_ = lean_box(0);
v_isShared_1295_ = v_isSharedCheck_1325_;
goto v_resetjp_1293_;
}
v_resetjp_1293_:
{
lean_object* v___x_1296_; lean_object* v_specBackwardRuleCache_1297_; lean_object* v_wpSplitBackwardRuleCache_1298_; lean_object* v_assertionSplitBackwardRuleCache_1299_; lean_object* v_latticeBackwardRuleCache_1300_; lean_object* v_frameBackwardRuleCache_1301_; lean_object* v_rintroBackwardRuleCache_1302_; lean_object* v_frameDB_1303_; lean_object* v_invariants_1304_; lean_object* v_vcs_1305_; lean_object* v_simpState_1306_; lean_object* v_fuel_1307_; lean_object* v_pendingJoinPoints_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1324_; 
v___x_1296_ = lean_st_ref_take(v___y_1264_);
v_specBackwardRuleCache_1297_ = lean_ctor_get(v___x_1296_, 0);
v_wpSplitBackwardRuleCache_1298_ = lean_ctor_get(v___x_1296_, 1);
v_assertionSplitBackwardRuleCache_1299_ = lean_ctor_get(v___x_1296_, 2);
v_latticeBackwardRuleCache_1300_ = lean_ctor_get(v___x_1296_, 3);
v_frameBackwardRuleCache_1301_ = lean_ctor_get(v___x_1296_, 4);
v_rintroBackwardRuleCache_1302_ = lean_ctor_get(v___x_1296_, 5);
v_frameDB_1303_ = lean_ctor_get(v___x_1296_, 6);
v_invariants_1304_ = lean_ctor_get(v___x_1296_, 7);
v_vcs_1305_ = lean_ctor_get(v___x_1296_, 8);
v_simpState_1306_ = lean_ctor_get(v___x_1296_, 9);
v_fuel_1307_ = lean_ctor_get(v___x_1296_, 10);
v_pendingJoinPoints_1308_ = lean_ctor_get(v___x_1296_, 11);
v_isSharedCheck_1324_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1310_ = v___x_1296_;
v_isShared_1311_ = v_isSharedCheck_1324_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_pendingJoinPoints_1308_);
lean_inc(v_fuel_1307_);
lean_inc(v_simpState_1306_);
lean_inc(v_vcs_1305_);
lean_inc(v_invariants_1304_);
lean_inc(v_frameDB_1303_);
lean_inc(v_rintroBackwardRuleCache_1302_);
lean_inc(v_frameBackwardRuleCache_1301_);
lean_inc(v_latticeBackwardRuleCache_1300_);
lean_inc(v_assertionSplitBackwardRuleCache_1299_);
lean_inc(v_wpSplitBackwardRuleCache_1298_);
lean_inc(v_specBackwardRuleCache_1297_);
lean_dec(v___x_1296_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1324_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1312_ = lean_box(0);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v_val_1290_);
v___x_1314_ = v___x_1283_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_toGoalState_1279_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v_val_1290_);
v___x_1314_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; lean_object* v___x_1317_; 
v___x_1315_ = lean_array_push(v_vcs_1305_, v___x_1314_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 8, v___x_1315_);
v___x_1317_ = v___x_1310_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v_specBackwardRuleCache_1297_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v_wpSplitBackwardRuleCache_1298_);
lean_ctor_set(v_reuseFailAlloc_1322_, 2, v_assertionSplitBackwardRuleCache_1299_);
lean_ctor_set(v_reuseFailAlloc_1322_, 3, v_latticeBackwardRuleCache_1300_);
lean_ctor_set(v_reuseFailAlloc_1322_, 4, v_frameBackwardRuleCache_1301_);
lean_ctor_set(v_reuseFailAlloc_1322_, 5, v_rintroBackwardRuleCache_1302_);
lean_ctor_set(v_reuseFailAlloc_1322_, 6, v_frameDB_1303_);
lean_ctor_set(v_reuseFailAlloc_1322_, 7, v_invariants_1304_);
lean_ctor_set(v_reuseFailAlloc_1322_, 8, v___x_1315_);
lean_ctor_set(v_reuseFailAlloc_1322_, 9, v_simpState_1306_);
lean_ctor_set(v_reuseFailAlloc_1322_, 10, v_fuel_1307_);
lean_ctor_set(v_reuseFailAlloc_1322_, 11, v_pendingJoinPoints_1308_);
v___x_1317_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1318_; lean_object* v___x_1320_; 
v___x_1318_ = lean_st_ref_put(v___y_1264_, v___x_1317_);
if (v_isShared_1295_ == 0)
{
lean_ctor_set(v___x_1294_, 0, v___x_1312_);
v___x_1320_ = v___x_1294_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v___x_1312_);
v___x_1320_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
return v___x_1320_;
}
}
}
}
}
}
else
{
lean_dec(v_val_1290_);
lean_del_object(v___x_1283_);
lean_dec_ref(v_toGoalState_1279_);
return v___x_1292_;
}
}
else
{
lean_object* v___x_1327_; lean_object* v___x_1329_; 
lean_dec(v_a_1286_);
lean_del_object(v___x_1283_);
lean_dec_ref(v_toGoalState_1279_);
v___x_1327_ = lean_box(0);
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 0, v___x_1327_);
v___x_1329_ = v___x_1288_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v___x_1327_);
v___x_1329_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
return v___x_1329_;
}
}
}
}
else
{
lean_object* v_a_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1339_; 
lean_del_object(v___x_1283_);
lean_dec_ref(v_toGoalState_1279_);
v_a_1332_ = lean_ctor_get(v___x_1285_, 0);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1334_ = v___x_1285_;
v_isShared_1335_ = v_isSharedCheck_1339_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_a_1332_);
lean_dec(v___x_1285_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1339_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1337_; 
if (v_isShared_1335_ == 0)
{
v___x_1337_ = v___x_1334_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v_a_1332_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
return v___x_1337_;
}
}
}
}
}
else
{
lean_object* v___x_1342_; lean_object* v___x_1344_; 
lean_dec_ref(v_toGoalState_1279_);
lean_dec(v_a_1275_);
v___x_1342_ = lean_box(0);
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 0, v___x_1342_);
v___x_1344_ = v___x_1277_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1342_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
}
}
else
{
lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
v_a_1347_ = lean_ctor_get(v___x_1274_, 0);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1274_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___x_1274_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v___x_1274_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
}
v___jp_1355_:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_emitVC___closed__0));
v___x_1371_ = l_Lean_Elab_Tactic_VCGen_Scope_simpGoal(v_scope_1246_, v___x_1370_, v_mvarId_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_);
if (lean_ptr_tag(v___x_1371_) == 0)
{
lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1382_; 
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1382_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1374_ = v___x_1371_;
v_isShared_1375_ = v_isSharedCheck_1382_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v___x_1371_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1382_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
if (!lean_is_scalar(v_a_1372_))
{
lean_object* v_mvarId_1380_; lean_object* v___x_1381_; 
lean_del_object(v___x_1374_);
lean_dec_ref(v_goal_1356_);
v_mvarId_1380_ = lean_ctor_get(v_a_1372_, 0);
lean_inc(v_mvarId_1380_);
lean_dec_ref_known(v_a_1372_, 1);
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v_toGoalState_1357_);
lean_ctor_set(v___x_1381_, 1, v_mvarId_1380_);
v_goal_1262_ = v___x_1381_;
v___y_1263_ = v___y_1359_;
v___y_1264_ = v___y_1360_;
v___y_1265_ = v___y_1361_;
v___y_1266_ = v___y_1362_;
v___y_1267_ = v___y_1363_;
v___y_1268_ = v___y_1364_;
v___y_1269_ = v___y_1365_;
v___y_1270_ = v___y_1366_;
v___y_1271_ = v___y_1367_;
v___y_1272_ = v___y_1368_;
v___y_1273_ = v___y_1369_;
goto v___jp_1261_;
}
else
switch(lean_unbox(v_a_1372_))
{
case 0:
{
lean_del_object(v___x_1374_);
lean_dec_ref(v_toGoalState_1357_);
v_goal_1262_ = v_goal_1356_;
v___y_1263_ = v___y_1359_;
v___y_1264_ = v___y_1360_;
v___y_1265_ = v___y_1361_;
v___y_1266_ = v___y_1362_;
v___y_1267_ = v___y_1363_;
v___y_1268_ = v___y_1364_;
v___y_1269_ = v___y_1365_;
v___y_1270_ = v___y_1366_;
v___y_1271_ = v___y_1367_;
v___y_1272_ = v___y_1368_;
v___y_1273_ = v___y_1369_;
goto v___jp_1261_;
}
case 1:
{
lean_object* v___x_1376_; lean_object* v___x_1378_; 
lean_dec_ref(v_toGoalState_1357_);
lean_dec_ref(v_goal_1356_);
v___x_1376_ = lean_box(0);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 0, v___x_1376_);
v___x_1378_ = v___x_1374_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1376_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1390_; 
lean_dec_ref(v_toGoalState_1357_);
lean_dec_ref(v_goal_1356_);
v_a_1383_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1390_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1390_ == 0)
{
v___x_1385_ = v___x_1371_;
v_isShared_1386_ = v_isSharedCheck_1390_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_a_1383_);
lean_dec(v___x_1371_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1390_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v___x_1388_; 
if (v_isShared_1386_ == 0)
{
v___x_1388_ = v___x_1385_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v_a_1383_);
v___x_1388_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
return v___x_1388_;
}
}
}
}
v_resetjp_1393_:
{
lean_object* v___x_1396_; 
v___x_1396_ = l_Lean_Elab_Tactic_VCGen_elimTopPre___redArg(v_mvarId_1392_, v_a_1249_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
if (lean_ptr_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; lean_object* v___x_1399_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc_n(v_a_1397_, 2);
lean_dec_ref_known(v___x_1396_, 1);
lean_inc_ref(v_toGoalState_1391_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 1, v_a_1397_);
v___x_1399_ = v___x_1394_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v_toGoalState_1391_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v_a_1397_);
v___x_1399_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
switch(lean_obj_tag(v_reason_1248_))
{
case 2:
{
goto v___jp_1400_;
}
case 3:
{
goto v___jp_1400_;
}
default: 
{
lean_dec(v_a_1397_);
lean_dec_ref(v_toGoalState_1391_);
lean_dec_ref(v_scope_1246_);
v_goal_1262_ = v___x_1399_;
v___y_1263_ = v_a_1249_;
v___y_1264_ = v_a_1250_;
v___y_1265_ = v_a_1251_;
v___y_1266_ = v_a_1252_;
v___y_1267_ = v_a_1253_;
v___y_1268_ = v_a_1254_;
v___y_1269_ = v_a_1255_;
v___y_1270_ = v_a_1256_;
v___y_1271_ = v_a_1257_;
v___y_1272_ = v_a_1258_;
v___y_1273_ = v_a_1259_;
goto v___jp_1261_;
}
}
v___jp_1400_:
{
lean_object* v___x_1401_; 
lean_inc(v_a_1397_);
v___x_1401_ = l_Lean_MVarId_getType(v_a_1397_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
if (lean_ptr_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; lean_object* v___x_1403_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc_n(v_a_1402_, 2);
lean_dec_ref_known(v___x_1401_, 1);
v___x_1403_ = l_Lean_Meta_Sym_instantiateMVarsS(v_a_1402_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
if (lean_ptr_tag(v___x_1403_) == 0)
{
lean_object* v_a_1404_; size_t v___x_1405_; size_t v___x_1406_; uint8_t v___x_1407_; 
v_a_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_a_1404_);
lean_dec_ref_known(v___x_1403_, 1);
v___x_1405_ = lean_ptr_addr(v_a_1402_);
lean_dec(v_a_1402_);
v___x_1406_ = lean_ptr_addr(v_a_1404_);
v___x_1407_ = lean_usize_dec_eq(v___x_1405_, v___x_1406_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; 
lean_dec_ref(v___x_1399_);
v___x_1408_ = l_Lean_MVarId_replaceTargetDefEqFast(v_a_1397_, v_a_1404_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
if (lean_ptr_tag(v___x_1408_) == 0)
{
lean_object* v_a_1409_; lean_object* v___x_1410_; 
v_a_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc_n(v_a_1409_, 2);
lean_dec_ref_known(v___x_1408_, 1);
lean_inc_ref(v_toGoalState_1391_);
v___x_1410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1410_, 0, v_toGoalState_1391_);
lean_ctor_set(v___x_1410_, 1, v_a_1409_);
v_goal_1356_ = v___x_1410_;
v_toGoalState_1357_ = v_toGoalState_1391_;
v_mvarId_1358_ = v_a_1409_;
v___y_1359_ = v_a_1249_;
v___y_1360_ = v_a_1250_;
v___y_1361_ = v_a_1251_;
v___y_1362_ = v_a_1252_;
v___y_1363_ = v_a_1253_;
v___y_1364_ = v_a_1254_;
v___y_1365_ = v_a_1255_;
v___y_1366_ = v_a_1256_;
v___y_1367_ = v_a_1257_;
v___y_1368_ = v_a_1258_;
v___y_1369_ = v_a_1259_;
goto v___jp_1355_;
}
else
{
lean_object* v_a_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1418_; 
lean_dec_ref(v_toGoalState_1391_);
lean_dec_ref(v_scope_1246_);
v_a_1411_ = lean_ctor_get(v___x_1408_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v___x_1408_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1413_ = v___x_1408_;
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_a_1411_);
lean_dec(v___x_1408_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v___x_1416_; 
if (v_isShared_1414_ == 0)
{
v___x_1416_ = v___x_1413_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_a_1411_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
}
}
else
{
lean_dec(v_a_1404_);
v_goal_1356_ = v___x_1399_;
v_toGoalState_1357_ = v_toGoalState_1391_;
v_mvarId_1358_ = v_a_1397_;
v___y_1359_ = v_a_1249_;
v___y_1360_ = v_a_1250_;
v___y_1361_ = v_a_1251_;
v___y_1362_ = v_a_1252_;
v___y_1363_ = v_a_1253_;
v___y_1364_ = v_a_1254_;
v___y_1365_ = v_a_1255_;
v___y_1366_ = v_a_1256_;
v___y_1367_ = v_a_1257_;
v___y_1368_ = v_a_1258_;
v___y_1369_ = v_a_1259_;
goto v___jp_1355_;
}
}
else
{
lean_object* v_a_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1426_; 
lean_dec(v_a_1402_);
lean_dec_ref(v___x_1399_);
lean_dec(v_a_1397_);
lean_dec_ref(v_toGoalState_1391_);
lean_dec_ref(v_scope_1246_);
v_a_1419_ = lean_ctor_get(v___x_1403_, 0);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___x_1403_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1421_ = v___x_1403_;
v_isShared_1422_ = v_isSharedCheck_1426_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_a_1419_);
lean_dec(v___x_1403_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1426_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1424_; 
if (v_isShared_1422_ == 0)
{
v___x_1424_ = v___x_1421_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v_a_1419_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
}
}
else
{
lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1434_; 
lean_dec_ref(v___x_1399_);
lean_dec(v_a_1397_);
lean_dec_ref(v_toGoalState_1391_);
lean_dec_ref(v_scope_1246_);
v_a_1427_ = lean_ctor_get(v___x_1401_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1401_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1429_ = v___x_1401_;
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_dec(v___x_1401_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1432_; 
if (v_isShared_1430_ == 0)
{
v___x_1432_ = v___x_1429_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_a_1427_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
}
}
}
else
{
lean_object* v_a_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1443_; 
lean_del_object(v___x_1394_);
lean_dec_ref(v_toGoalState_1391_);
lean_dec_ref(v_scope_1246_);
v_a_1436_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1438_ = v___x_1396_;
v_isShared_1439_ = v_isSharedCheck_1443_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_a_1436_);
lean_dec(v___x_1396_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1443_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1441_; 
if (v_isShared_1439_ == 0)
{
v___x_1441_ = v___x_1438_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_a_1436_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_emitVC___boxed(lean_object* v_scope_1445_, lean_object* v_goal_1446_, lean_object* v_reason_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_){
_start:
{
lean_object* v_res_1460_; 
v_res_1460_ = l_Lean_Elab_Tactic_VCGen_emitVC(v_scope_1445_, v_goal_1446_, v_reason_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_);
lean_dec(v_a_1458_);
lean_dec_ref(v_a_1457_);
lean_dec(v_a_1456_);
lean_dec_ref(v_a_1455_);
lean_dec(v_a_1454_);
lean_dec_ref(v_a_1453_);
lean_dec(v_a_1452_);
lean_dec_ref(v_a_1451_);
lean_dec(v_a_1450_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
lean_dec(v_reason_1447_);
return v_res_1460_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_1461_, lean_object* v_k_1462_, uint8_t v_miss_1463_, size_t v_i_1464_){
_start:
{
size_t v___x_1465_; uint8_t v___x_1466_; 
v___x_1465_ = lean_array_size(v_keys_1461_);
v___x_1466_ = lean_usize_dec_lt(v_i_1464_, v___x_1465_);
if (v___x_1466_ == 0)
{
return v_miss_1463_;
}
else
{
lean_object* v_key_1467_; uint8_t v___x_1468_; 
v_key_1467_ = lean_array_uget_borrowed(v_keys_1461_, v_i_1464_);
v___x_1468_ = l_Lean_instBEqMVarId_beq(v_k_1462_, v_key_1467_);
if (v___x_1468_ == 0)
{
size_t v___x_1469_; size_t v___x_1470_; 
v___x_1469_ = ((size_t)1ULL);
v___x_1470_ = lean_usize_add(v_i_1464_, v___x_1469_);
v_i_1464_ = v___x_1470_;
goto _start;
}
else
{
return v___x_1468_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_1472_, lean_object* v_k_1473_, lean_object* v_miss_1474_, lean_object* v_i_1475_){
_start:
{
uint8_t v_miss_boxed_1476_; size_t v_i_boxed_1477_; uint8_t v_res_1478_; lean_object* v_r_1479_; 
v_miss_boxed_1476_ = lean_unbox(v_miss_1474_);
v_i_boxed_1477_ = lean_unbox_usize(v_i_1475_);
lean_dec(v_i_1475_);
v_res_1478_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_1472_, v_k_1473_, v_miss_boxed_1476_, v_i_boxed_1477_);
lean_dec(v_k_1473_);
lean_dec_ref(v_keys_1472_);
v_r_1479_ = lean_box(v_res_1478_);
return v_r_1479_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1480_, size_t v_x_1481_, lean_object* v_x_1482_){
_start:
{
if (lean_ptr_tag(v_x_1480_) == 0)
{
lean_object* v_es_1483_; lean_object* v___x_1484_; size_t v___x_1485_; size_t v___x_1486_; lean_object* v_j_1487_; lean_object* v___x_1488_; 
v_es_1483_ = lean_ctor_get(v_x_1480_, 0);
v___x_1484_ = lean_box(2);
v___x_1485_ = ((size_t)31ULL);
v___x_1486_ = lean_usize_land(v_x_1481_, v___x_1485_);
v_j_1487_ = lean_usize_to_nat(v___x_1486_);
v___x_1488_ = lean_array_get_borrowed(v___x_1484_, v_es_1483_, v_j_1487_);
lean_dec(v_j_1487_);
switch(lean_obj_tag(v___x_1488_))
{
case 0:
{
lean_object* v_key_1489_; uint8_t v___x_1490_; 
v_key_1489_ = lean_ctor_get(v___x_1488_, 0);
v___x_1490_ = l_Lean_instBEqMVarId_beq(v_x_1482_, v_key_1489_);
return v___x_1490_;
}
case 1:
{
lean_object* v_node_1491_; size_t v___x_1492_; size_t v___x_1493_; 
v_node_1491_ = lean_ctor_get(v___x_1488_, 0);
v___x_1492_ = ((size_t)5ULL);
v___x_1493_ = lean_usize_shift_right(v_x_1481_, v___x_1492_);
v_x_1480_ = v_node_1491_;
v_x_1481_ = v___x_1493_;
goto _start;
}
case 2:
{
uint8_t v___x_1495_; 
v___x_1495_ = 0;
return v___x_1495_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1496_; uint8_t v___x_1497_; size_t v_i_1498_; uint8_t v___x_1499_; 
v_ks_1496_ = lean_ctor_get(v_x_1480_, 0);
v___x_1497_ = 0;
v_i_1498_ = ((size_t)0ULL);
v___x_1499_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_1496_, v_x_1482_, v___x_1497_, v_i_1498_);
return v___x_1499_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1500_, lean_object* v_x_1501_, lean_object* v_x_1502_){
_start:
{
size_t v_x_18017__boxed_1503_; uint8_t v_res_1504_; lean_object* v_r_1505_; 
v_x_18017__boxed_1503_ = lean_unbox_usize(v_x_1501_);
lean_dec(v_x_1501_);
v_res_1504_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(v_x_1500_, v_x_18017__boxed_1503_, v_x_1502_);
lean_dec(v_x_1502_);
lean_dec_ref(v_x_1500_);
v_r_1505_ = lean_box(v_res_1504_);
return v_r_1505_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(lean_object* v_x_1506_, lean_object* v_x_1507_){
_start:
{
uint64_t v___x_1508_; size_t v___x_1509_; uint8_t v___x_1510_; 
v___x_1508_ = l_Lean_instHashableMVarId_hash(v_x_1507_);
v___x_1509_ = lean_uint64_to_usize(v___x_1508_);
v___x_1510_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(v_x_1506_, v___x_1509_, v_x_1507_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg___boxed(lean_object* v_x_1511_, lean_object* v_x_1512_){
_start:
{
uint8_t v_res_1513_; lean_object* v_r_1514_; 
v_res_1513_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_x_1511_, v_x_1512_);
lean_dec(v_x_1512_);
lean_dec_ref(v_x_1511_);
v_r_1514_ = lean_box(v_res_1513_);
return v_r_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(lean_object* v_mvarId_1515_, lean_object* v___y_1516_){
_start:
{
lean_object* v___x_1518_; lean_object* v_mctx_1519_; lean_object* v_eAssignment_1520_; uint8_t v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1518_ = lean_st_ref_get(v___y_1516_);
v_mctx_1519_ = lean_ctor_get(v___x_1518_, 0);
lean_inc_ref(v_mctx_1519_);
lean_dec(v___x_1518_);
v_eAssignment_1520_ = lean_ctor_get(v_mctx_1519_, 8);
lean_inc_ref(v_eAssignment_1520_);
lean_dec_ref(v_mctx_1519_);
v___x_1521_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_eAssignment_1520_, v_mvarId_1515_);
lean_dec_ref(v_eAssignment_1520_);
v___x_1522_ = lean_box(v___x_1521_);
v___x_1523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg___boxed(lean_object* v_mvarId_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(v_mvarId_1524_, v___y_1525_);
lean_dec(v___y_1525_);
lean_dec(v_mvarId_1524_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(lean_object* v___x_1528_, lean_object* v_scope_1529_, size_t v_sz_1530_, size_t v_i_1531_, lean_object* v_bs_1532_){
_start:
{
uint8_t v___x_1533_; 
v___x_1533_ = lean_usize_dec_lt(v_i_1531_, v_sz_1530_);
if (v___x_1533_ == 0)
{
lean_dec_ref(v_scope_1529_);
lean_dec_ref(v___x_1528_);
return v_bs_1532_;
}
else
{
lean_object* v_v_1534_; lean_object* v___x_1535_; lean_object* v_bs_x27_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; size_t v___x_1539_; size_t v___x_1540_; lean_object* v___x_1541_; 
v_v_1534_ = lean_array_uget(v_bs_1532_, v_i_1531_);
v___x_1535_ = lean_unsigned_to_nat(0u);
v_bs_x27_1536_ = lean_array_uset(v_bs_1532_, v_i_1531_, v___x_1535_);
lean_inc_ref(v___x_1528_);
v___x_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1528_);
lean_ctor_set(v___x_1537_, 1, v_v_1534_);
lean_inc_ref(v_scope_1529_);
v___x_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
lean_ctor_set(v___x_1538_, 1, v_scope_1529_);
v___x_1539_ = ((size_t)1ULL);
v___x_1540_ = lean_usize_add(v_i_1531_, v___x_1539_);
v___x_1541_ = lean_array_uset(v_bs_x27_1536_, v_i_1531_, v___x_1538_);
v_i_1531_ = v___x_1540_;
v_bs_1532_ = v___x_1541_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1___boxed(lean_object* v___x_1543_, lean_object* v_scope_1544_, lean_object* v_sz_1545_, lean_object* v_i_1546_, lean_object* v_bs_1547_){
_start:
{
size_t v_sz_boxed_1548_; size_t v_i_boxed_1549_; lean_object* v_res_1550_; 
v_sz_boxed_1548_ = lean_unbox_usize(v_sz_1545_);
lean_dec(v_sz_1545_);
v_i_boxed_1549_ = lean_unbox_usize(v_i_1546_);
lean_dec(v_i_1546_);
v_res_1550_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(v___x_1543_, v_scope_1544_, v_sz_boxed_1548_, v_i_boxed_1549_, v_bs_1547_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(lean_object* v_a_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; uint8_t v___x_1567_; 
v___x_1564_ = lean_array_get_size(v_a_1551_);
v___x_1565_ = lean_unsigned_to_nat(1u);
v___x_1566_ = lean_nat_sub(v___x_1564_, v___x_1565_);
v___x_1567_ = lean_nat_dec_lt(v___x_1566_, v___x_1564_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; 
lean_dec(v___x_1566_);
v___x_1568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1568_, 0, v_a_1551_);
return v___x_1568_;
}
else
{
lean_object* v___x_1569_; lean_object* v_goal_1570_; lean_object* v_scope_1571_; lean_object* v_toGoalState_1572_; lean_object* v_mvarId_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1656_; 
v___x_1569_ = lean_array_fget_borrowed(v_a_1551_, v___x_1566_);
lean_dec(v___x_1566_);
v_goal_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc_ref(v_goal_1570_);
v_scope_1571_ = lean_ctor_get(v___x_1569_, 1);
lean_inc_ref(v_scope_1571_);
v_toGoalState_1572_ = lean_ctor_get(v_goal_1570_, 0);
v_mvarId_1573_ = lean_ctor_get(v_goal_1570_, 1);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_goal_1570_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1575_ = v_goal_1570_;
v_isShared_1576_ = v_isSharedCheck_1656_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_mvarId_1573_);
lean_inc(v_toGoalState_1572_);
lean_dec(v_goal_1570_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1656_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = lean_array_pop(v_a_1551_);
v___x_1578_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(v_mvarId_1573_, v___y_1560_);
if (lean_ptr_tag(v___x_1578_) == 0)
{
lean_object* v_a_1579_; uint8_t v___x_1580_; 
v_a_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_a_1579_);
lean_dec_ref_known(v___x_1578_, 1);
v___x_1580_ = lean_unbox(v_a_1579_);
lean_dec(v_a_1579_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; 
v___x_1581_ = l_Lean_Elab_Tactic_VCGen_finalizeJoinPoint(v_mvarId_1573_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
if (lean_ptr_tag(v___x_1581_) == 0)
{
lean_object* v_a_1582_; lean_object* v___x_1584_; 
v_a_1582_ = lean_ctor_get(v___x_1581_, 0);
lean_inc(v_a_1582_);
lean_dec_ref_known(v___x_1581_, 1);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 1, v_a_1582_);
v___x_1584_ = v___x_1575_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_toGoalState_1572_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_a_1582_);
v___x_1584_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
lean_object* v___x_1585_; 
v___x_1585_ = l_Lean_Elab_Tactic_VCGen_processHypotheses___redArg(v___x_1584_, v___y_1552_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
if (lean_ptr_tag(v___x_1585_) == 0)
{
lean_object* v_a_1586_; lean_object* v_toGoalState_1587_; uint8_t v_inconsistent_1588_; 
v_a_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_a_1586_);
lean_dec_ref_known(v___x_1585_, 1);
v_toGoalState_1587_ = lean_ctor_get(v_a_1586_, 0);
v_inconsistent_1588_ = lean_ctor_get_uint8(v_toGoalState_1587_, sizeof(void*)*22 + 8);
if (v_inconsistent_1588_ == 0)
{
lean_object* v_mvarId_1589_; lean_object* v___x_1590_; 
v_mvarId_1589_ = lean_ctor_get(v_a_1586_, 1);
lean_inc(v_mvarId_1589_);
lean_inc_ref(v_scope_1571_);
v___x_1590_ = l_Lean_Elab_Tactic_VCGen_solve(v_scope_1571_, v_mvarId_1589_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
if (lean_ptr_tag(v___x_1590_) == 0)
{
lean_object* v_a_1591_; 
v_a_1591_ = lean_ctor_get(v___x_1590_, 0);
lean_inc(v_a_1591_);
lean_dec_ref_known(v___x_1590_, 1);
if (lean_obj_tag(v_a_1591_) == 0)
{
lean_object* v_scope_1592_; lean_object* v_subgoals_1593_; lean_object* v___x_1594_; 
lean_inc_ref(v_toGoalState_1587_);
lean_dec(v_a_1586_);
lean_dec_ref(v_scope_1571_);
v_scope_1592_ = lean_ctor_get(v_a_1591_, 0);
lean_inc_ref(v_scope_1592_);
v_subgoals_1593_ = lean_ctor_get(v_a_1591_, 1);
lean_inc(v_subgoals_1593_);
lean_dec_ref_known(v_a_1591_, 2);
v___x_1594_ = l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals(v_subgoals_1593_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
lean_dec(v_subgoals_1593_);
if (lean_ptr_tag(v___x_1594_) == 0)
{
lean_object* v_a_1595_; lean_object* v___x_1596_; size_t v_sz_1597_; size_t v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v_a_1595_ = lean_ctor_get(v___x_1594_, 0);
lean_inc(v_a_1595_);
lean_dec_ref_known(v___x_1594_, 1);
v___x_1596_ = l_Array_reverse___redArg(v_a_1595_);
v_sz_1597_ = lean_array_size(v___x_1596_);
v___x_1598_ = ((size_t)0ULL);
v___x_1599_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_work_spec__1(v_toGoalState_1587_, v_scope_1592_, v_sz_1597_, v___x_1598_, v___x_1596_);
v___x_1600_ = l_Array_append___redArg(v___x_1577_, v___x_1599_);
lean_dec_ref(v___x_1599_);
v_a_1551_ = v___x_1600_;
goto _start;
}
else
{
lean_object* v_a_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1609_; 
lean_dec_ref(v_scope_1592_);
lean_dec_ref(v_toGoalState_1587_);
lean_dec_ref(v___x_1577_);
v_a_1602_ = lean_ctor_get(v___x_1594_, 0);
v_isSharedCheck_1609_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1609_ == 0)
{
v___x_1604_ = v___x_1594_;
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_a_1602_);
lean_dec(v___x_1594_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1607_; 
if (v_isShared_1605_ == 0)
{
v___x_1607_ = v___x_1604_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_a_1602_);
v___x_1607_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
return v___x_1607_;
}
}
}
}
else
{
lean_object* v_reason_1610_; lean_object* v___x_1611_; 
v_reason_1610_ = lean_ctor_get(v_a_1591_, 0);
lean_inc(v_reason_1610_);
lean_dec_ref_known(v_a_1591_, 1);
v___x_1611_ = l_Lean_Elab_Tactic_VCGen_emitVC(v_scope_1571_, v_a_1586_, v_reason_1610_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
lean_dec(v_reason_1610_);
if (lean_ptr_tag(v___x_1611_) == 0)
{
lean_dec_ref_known(v___x_1611_, 1);
v_a_1551_ = v___x_1577_;
goto _start;
}
else
{
lean_object* v_a_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1620_; 
lean_dec_ref(v___x_1577_);
v_a_1613_ = lean_ctor_get(v___x_1611_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1615_ = v___x_1611_;
v_isShared_1616_ = v_isSharedCheck_1620_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_a_1613_);
lean_dec(v___x_1611_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1620_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1618_; 
if (v_isShared_1616_ == 0)
{
v___x_1618_ = v___x_1615_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v_a_1613_);
v___x_1618_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
return v___x_1618_;
}
}
}
}
}
else
{
lean_object* v_a_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1628_; 
lean_dec(v_a_1586_);
lean_dec_ref(v___x_1577_);
lean_dec_ref(v_scope_1571_);
v_a_1621_ = lean_ctor_get(v___x_1590_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1590_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1623_ = v___x_1590_;
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_a_1621_);
lean_dec(v___x_1590_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v___x_1626_; 
if (v_isShared_1624_ == 0)
{
v___x_1626_ = v___x_1623_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_a_1621_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
else
{
lean_dec(v_a_1586_);
lean_dec_ref(v_scope_1571_);
v_a_1551_ = v___x_1577_;
goto _start;
}
}
else
{
lean_object* v_a_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1637_; 
lean_dec_ref(v___x_1577_);
lean_dec_ref(v_scope_1571_);
v_a_1630_ = lean_ctor_get(v___x_1585_, 0);
v_isSharedCheck_1637_ = !lean_is_exclusive(v___x_1585_);
if (v_isSharedCheck_1637_ == 0)
{
v___x_1632_ = v___x_1585_;
v_isShared_1633_ = v_isSharedCheck_1637_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_a_1630_);
lean_dec(v___x_1585_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1637_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___x_1635_; 
if (v_isShared_1633_ == 0)
{
v___x_1635_ = v___x_1632_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_a_1630_);
v___x_1635_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
return v___x_1635_;
}
}
}
}
}
else
{
lean_object* v_a_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1646_; 
lean_dec_ref(v___x_1577_);
lean_del_object(v___x_1575_);
lean_dec_ref(v_toGoalState_1572_);
lean_dec_ref(v_scope_1571_);
v_a_1639_ = lean_ctor_get(v___x_1581_, 0);
v_isSharedCheck_1646_ = !lean_is_exclusive(v___x_1581_);
if (v_isSharedCheck_1646_ == 0)
{
v___x_1641_ = v___x_1581_;
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_a_1639_);
lean_dec(v___x_1581_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1644_; 
if (v_isShared_1642_ == 0)
{
v___x_1644_ = v___x_1641_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v_a_1639_);
v___x_1644_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return v___x_1644_;
}
}
}
}
else
{
lean_del_object(v___x_1575_);
lean_dec(v_mvarId_1573_);
lean_dec_ref(v_toGoalState_1572_);
lean_dec_ref(v_scope_1571_);
v_a_1551_ = v___x_1577_;
goto _start;
}
}
else
{
lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1655_; 
lean_dec_ref(v___x_1577_);
lean_del_object(v___x_1575_);
lean_dec(v_mvarId_1573_);
lean_dec_ref(v_toGoalState_1572_);
lean_dec_ref(v_scope_1571_);
v_a_1648_ = lean_ctor_get(v___x_1578_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1578_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1650_ = v___x_1578_;
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_dec(v___x_1578_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1648_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg___boxed(lean_object* v_a_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(v_a_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
lean_dec(v___y_1668_);
lean_dec_ref(v___y_1667_);
lean_dec(v___y_1666_);
lean_dec_ref(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1663_);
lean_dec(v___y_1662_);
lean_dec_ref(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_work(lean_object* v_scope_1671_, lean_object* v_goal_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
lean_object* v_toGoalState_1685_; lean_object* v_mvarId_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1725_; 
v_toGoalState_1685_ = lean_ctor_get(v_goal_1672_, 0);
v_mvarId_1686_ = lean_ctor_get(v_goal_1672_, 1);
v_isSharedCheck_1725_ = !lean_is_exclusive(v_goal_1672_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1688_ = v_goal_1672_;
v_isShared_1689_ = v_isSharedCheck_1725_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_mvarId_1686_);
lean_inc(v_toGoalState_1685_);
lean_dec(v_goal_1672_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1725_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Lean_Meta_Sym_preprocessMVar(v_mvarId_1686_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
if (lean_ptr_tag(v___x_1690_) == 0)
{
lean_object* v_a_1691_; lean_object* v___x_1693_; 
v_a_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___x_1690_, 1);
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 1, v_a_1691_);
v___x_1693_ = v___x_1688_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v_toGoalState_1685_);
lean_ctor_set(v_reuseFailAlloc_1716_, 1, v_a_1691_);
v___x_1693_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1694_, 0, v___x_1693_);
lean_ctor_set(v___x_1694_, 1, v_scope_1671_);
v___x_1695_ = lean_unsigned_to_nat(1u);
v___x_1696_ = lean_mk_empty_array_with_capacity(v___x_1695_);
v___x_1697_ = lean_array_push(v___x_1696_, v___x_1694_);
v___x_1698_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(v___x_1697_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
if (lean_ptr_tag(v___x_1698_) == 0)
{
lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1706_; 
v_isSharedCheck_1706_ = !lean_is_exclusive(v___x_1698_);
if (v_isSharedCheck_1706_ == 0)
{
lean_object* v_unused_1707_; 
v_unused_1707_ = lean_ctor_get(v___x_1698_, 0);
lean_dec(v_unused_1707_);
v___x_1700_ = v___x_1698_;
v_isShared_1701_ = v_isSharedCheck_1706_;
goto v_resetjp_1699_;
}
else
{
lean_dec(v___x_1698_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1706_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1702_; lean_object* v___x_1704_; 
v___x_1702_ = lean_box(0);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 0, v___x_1702_);
v___x_1704_ = v___x_1700_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v___x_1702_);
v___x_1704_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
return v___x_1704_;
}
}
}
else
{
lean_object* v_a_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1715_; 
v_a_1708_ = lean_ctor_get(v___x_1698_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1698_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1710_ = v___x_1698_;
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
else
{
lean_inc(v_a_1708_);
lean_dec(v___x_1698_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1713_; 
if (v_isShared_1711_ == 0)
{
v___x_1713_ = v___x_1710_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_a_1708_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
}
}
else
{
lean_object* v_a_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1724_; 
lean_del_object(v___x_1688_);
lean_dec_ref(v_toGoalState_1685_);
lean_dec_ref(v_scope_1671_);
v_a_1717_ = lean_ctor_get(v___x_1690_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1719_ = v___x_1690_;
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_a_1717_);
lean_dec(v___x_1690_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1722_; 
if (v_isShared_1720_ == 0)
{
v___x_1722_ = v___x_1719_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_a_1717_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_work___boxed(lean_object* v_scope_1726_, lean_object* v_goal_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l_Lean_Elab_Tactic_VCGen_work(v_scope_1726_, v_goal_1727_, v_a_1728_, v_a_1729_, v_a_1730_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_);
lean_dec(v_a_1738_);
lean_dec_ref(v_a_1737_);
lean_dec(v_a_1736_);
lean_dec_ref(v_a_1735_);
lean_dec(v_a_1734_);
lean_dec_ref(v_a_1733_);
lean_dec(v_a_1732_);
lean_dec_ref(v_a_1731_);
lean_dec(v_a_1730_);
lean_dec(v_a_1729_);
lean_dec_ref(v_a_1728_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0(lean_object* v_mvarId_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___redArg(v_mvarId_1741_, v___y_1750_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0___boxed(lean_object* v_mvarId_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0(v_mvarId_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
lean_dec(v_mvarId_1755_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2(lean_object* v_inst_1769_, lean_object* v_a_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___redArg(v_a_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2___boxed(lean_object* v_inst_1784_, lean_object* v_a_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Tactic_VCGen_work_spec__2(v_inst_1784_, v_a_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
return v_res_1798_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0(lean_object* v_00_u03b2_1799_, lean_object* v_x_1800_, lean_object* v_x_1801_){
_start:
{
uint8_t v___x_1802_; 
v___x_1802_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_x_1800_, v_x_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1803_, lean_object* v_x_1804_, lean_object* v_x_1805_){
_start:
{
uint8_t v_res_1806_; lean_object* v_r_1807_; 
v_res_1806_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0(v_00_u03b2_1803_, v_x_1804_, v_x_1805_);
lean_dec(v_x_1805_);
lean_dec_ref(v_x_1804_);
v_r_1807_ = lean_box(v_res_1806_);
return v_r_1807_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1808_, lean_object* v_x_1809_, size_t v_x_1810_, lean_object* v_x_1811_){
_start:
{
uint8_t v___x_1812_; 
v___x_1812_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___redArg(v_x_1809_, v_x_1810_, v_x_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1813_, lean_object* v_x_1814_, lean_object* v_x_1815_, lean_object* v_x_1816_){
_start:
{
size_t v_x_18482__boxed_1817_; uint8_t v_res_1818_; lean_object* v_r_1819_; 
v_x_18482__boxed_1817_ = lean_unbox_usize(v_x_1815_);
lean_dec(v_x_1815_);
v_res_1818_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1(v_00_u03b2_1813_, v_x_1814_, v_x_18482__boxed_1817_, v_x_1816_);
lean_dec(v_x_1816_);
lean_dec_ref(v_x_1814_);
v_r_1819_ = lean_box(v_res_1818_);
return v_r_1819_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_1820_, lean_object* v_keys_1821_, lean_object* v_vals_1822_, lean_object* v_heq_1823_, lean_object* v_k_1824_, uint8_t v_miss_1825_, size_t v_i_1826_){
_start:
{
uint8_t v___x_1827_; 
v___x_1827_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_1821_, v_k_1824_, v_miss_1825_, v_i_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_1828_, lean_object* v_keys_1829_, lean_object* v_vals_1830_, lean_object* v_heq_1831_, lean_object* v_k_1832_, lean_object* v_miss_1833_, lean_object* v_i_1834_){
_start:
{
uint8_t v_miss_boxed_1835_; size_t v_i_boxed_1836_; uint8_t v_res_1837_; lean_object* v_r_1838_; 
v_miss_boxed_1835_ = lean_unbox(v_miss_1833_);
v_i_boxed_1836_ = lean_unbox_usize(v_i_1834_);
lean_dec(v_i_1834_);
v_res_1837_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_1828_, v_keys_1829_, v_vals_1830_, v_heq_1831_, v_k_1832_, v_miss_boxed_1835_, v_i_boxed_1836_);
lean_dec(v_k_1832_);
lean_dec_ref(v_vals_1830_);
lean_dec_ref(v_keys_1829_);
v_r_1838_ = lean_box(v_res_1837_);
return v_r_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(lean_object* v_x_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
lean_object* v_config_1850_; lean_object* v_sharedExprs_1851_; uint8_t v_verbose_1852_; uint8_t v_enforceUnfoldReducible_1853_; uint8_t v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v_config_1850_ = lean_ctor_get(v___y_1843_, 1);
v_sharedExprs_1851_ = lean_ctor_get(v___y_1843_, 0);
v_verbose_1852_ = lean_ctor_get_uint8(v_config_1850_, 0);
v_enforceUnfoldReducible_1853_ = lean_ctor_get_uint8(v_config_1850_, 1);
v___x_1854_ = 0;
v___x_1855_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_1855_, 0, v_verbose_1852_);
lean_ctor_set_uint8(v___x_1855_, 1, v_enforceUnfoldReducible_1853_);
lean_ctor_set_uint8(v___x_1855_, 2, v___x_1854_);
lean_inc_ref(v_sharedExprs_1851_);
v___x_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1856_, 0, v_sharedExprs_1851_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
lean_inc(v___y_1848_);
lean_inc_ref(v___y_1847_);
lean_inc(v___y_1846_);
lean_inc_ref(v___y_1845_);
lean_inc(v___y_1844_);
lean_inc(v___y_1842_);
lean_inc_ref(v___y_1841_);
lean_inc(v___y_1840_);
v___x_1857_ = lean_apply_10(v_x_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___x_1856_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, lean_box(0));
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg___boxed(lean_object* v_x_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
lean_object* v_res_1869_; 
v_res_1869_ = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(v_x_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v___y_1865_);
lean_dec_ref(v___y_1864_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1859_);
return v_res_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1(lean_object* v_00_u03b1_1870_, lean_object* v_x_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_){
_start:
{
lean_object* v___x_1882_; 
v___x_1882_ = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(v_x_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___boxed(lean_object* v_00_u03b1_1883_, lean_object* v_x_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_){
_start:
{
lean_object* v_res_1895_; 
v_res_1895_ = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1(v_00_u03b1_1883_, v_x_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_, v___y_1893_);
lean_dec(v___y_1893_);
lean_dec_ref(v___y_1892_);
lean_dec(v___y_1891_);
lean_dec_ref(v___y_1890_);
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___lam__0(lean_object* v_initState_1896_, lean_object* v_scope_1897_, lean_object* v_goal_1898_, lean_object* v_ctx_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1910_ = lean_st_mk_ref(v_initState_1896_);
v___x_1911_ = l_Lean_Elab_Tactic_VCGen_work(v_scope_1897_, v_goal_1898_, v_ctx_1899_, v___x_1910_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_);
if (lean_ptr_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1921_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1914_ = v___x_1911_;
v_isShared_1915_ = v_isSharedCheck_1921_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_a_1912_);
lean_dec(v___x_1911_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1921_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1919_; 
v___x_1916_ = lean_st_ref_get(v___x_1910_);
lean_dec(v___x_1910_);
v___x_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1917_, 0, v_a_1912_);
lean_ctor_set(v___x_1917_, 1, v___x_1916_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1917_);
v___x_1919_ = v___x_1914_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1917_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
else
{
lean_object* v_a_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1929_; 
lean_dec(v___x_1910_);
v_a_1922_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1929_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1924_ = v___x_1911_;
v_isShared_1925_ = v_isSharedCheck_1929_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_a_1922_);
lean_dec(v___x_1911_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1929_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___x_1927_; 
if (v_isShared_1925_ == 0)
{
v___x_1927_ = v___x_1924_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v_a_1922_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___lam__0___boxed(lean_object* v_initState_1930_, lean_object* v_scope_1931_, lean_object* v_goal_1932_, lean_object* v_ctx_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l_Lean_Elab_Tactic_VCGen_run___lam__0(v_initState_1930_, v_scope_1931_, v_goal_1932_, v_ctx_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec(v___y_1934_);
lean_dec_ref(v_ctx_1933_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(lean_object* v_mvarId_1945_, lean_object* v___y_1946_){
_start:
{
lean_object* v___x_1948_; lean_object* v_mctx_1949_; lean_object* v_eAssignment_1950_; uint8_t v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; 
v___x_1948_ = lean_st_ref_get(v___y_1946_);
v_mctx_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc_ref(v_mctx_1949_);
lean_dec(v___x_1948_);
v_eAssignment_1950_ = lean_ctor_get(v_mctx_1949_, 8);
lean_inc_ref(v_eAssignment_1950_);
lean_dec_ref(v_mctx_1949_);
v___x_1951_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_work_spec__0_spec__0___redArg(v_eAssignment_1950_, v_mvarId_1945_);
lean_dec_ref(v_eAssignment_1950_);
v___x_1952_ = lean_box(v___x_1951_);
v___x_1953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1952_);
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg___boxed(lean_object* v_mvarId_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(v_mvarId_1954_, v___y_1955_);
lean_dec(v___y_1955_);
lean_dec(v_mvarId_1954_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(lean_object* v_as_1958_, size_t v_i_1959_, size_t v_stop_1960_, lean_object* v_b_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_){
_start:
{
lean_object* v_a_1973_; uint8_t v___x_1977_; 
v___x_1977_ = lean_usize_dec_eq(v_i_1959_, v_stop_1960_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; lean_object* v_mvarId_1979_; lean_object* v___x_1980_; 
v___x_1978_ = lean_array_uget_borrowed(v_as_1958_, v_i_1959_);
v_mvarId_1979_ = lean_ctor_get(v___x_1978_, 1);
v___x_1980_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(v_mvarId_1979_, v___y_1968_);
if (lean_ptr_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; uint8_t v___x_1982_; 
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
lean_inc(v_a_1981_);
lean_dec_ref_known(v___x_1980_, 1);
v___x_1982_ = lean_unbox(v_a_1981_);
lean_dec(v_a_1981_);
if (v___x_1982_ == 0)
{
lean_object* v___x_1983_; 
lean_inc(v___x_1978_);
v___x_1983_ = lean_array_push(v_b_1961_, v___x_1978_);
v_a_1973_ = v___x_1983_;
goto v___jp_1972_;
}
else
{
v_a_1973_ = v_b_1961_;
goto v___jp_1972_;
}
}
else
{
lean_object* v_a_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1991_; 
lean_dec_ref(v_b_1961_);
v_a_1984_ = lean_ctor_get(v___x_1980_, 0);
v_isSharedCheck_1991_ = !lean_is_exclusive(v___x_1980_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1986_ = v___x_1980_;
v_isShared_1987_ = v_isSharedCheck_1991_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_a_1984_);
lean_dec(v___x_1980_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1991_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1989_; 
if (v_isShared_1987_ == 0)
{
v___x_1989_ = v___x_1986_;
goto v_reusejp_1988_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_a_1984_);
v___x_1989_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1988_;
}
v_reusejp_1988_:
{
return v___x_1989_;
}
}
}
}
else
{
lean_object* v___x_1992_; 
v___x_1992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1992_, 0, v_b_1961_);
return v___x_1992_;
}
v___jp_1972_:
{
size_t v___x_1974_; size_t v___x_1975_; 
v___x_1974_ = ((size_t)1ULL);
v___x_1975_ = lean_usize_add(v_i_1959_, v___x_1974_);
v_i_1959_ = v___x_1975_;
v_b_1961_ = v_a_1973_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5___boxed(lean_object* v_as_1993_, lean_object* v_i_1994_, lean_object* v_stop_1995_, lean_object* v_b_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
size_t v_i_boxed_2007_; size_t v_stop_boxed_2008_; lean_object* v_res_2009_; 
v_i_boxed_2007_ = lean_unbox_usize(v_i_1994_);
lean_dec(v_i_1994_);
v_stop_boxed_2008_ = lean_unbox_usize(v_stop_1995_);
lean_dec(v_stop_1995_);
v_res_2009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(v_as_1993_, v_i_boxed_2007_, v_stop_boxed_2008_, v_b_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
lean_dec(v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v___y_1997_);
lean_dec_ref(v_as_1993_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(size_t v_sz_2011_, size_t v_i_2012_, lean_object* v_bs_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_){
_start:
{
uint8_t v___x_2019_; 
v___x_2019_ = lean_usize_dec_lt(v_i_2012_, v_sz_2011_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; 
v___x_2020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2020_, 0, v_bs_2013_);
return v___x_2020_;
}
else
{
lean_object* v_v_2021_; lean_object* v_mvarId_2022_; lean_object* v___x_2023_; lean_object* v_bs_x27_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v_v_2021_ = lean_array_uget_borrowed(v_bs_2013_, v_i_2012_);
v_mvarId_2022_ = lean_ctor_get(v_v_2021_, 1);
lean_inc_n(v_mvarId_2022_, 2);
v___x_2023_ = lean_unsigned_to_nat(0u);
v_bs_x27_2024_ = lean_array_uset(v_bs_2013_, v_i_2012_, v___x_2023_);
v___x_2025_ = lean_usize_to_nat(v_i_2012_);
v___x_2026_ = l_Lean_MVarId_getTag(v_mvarId_2022_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_);
if (lean_ptr_tag(v___x_2026_) == 0)
{
lean_object* v_a_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v_a_2027_ = lean_ctor_get(v___x_2026_, 0);
lean_inc(v_a_2027_);
lean_dec_ref_known(v___x_2026_, 1);
v___x_2028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___closed__0));
v___x_2029_ = lean_unsigned_to_nat(1u);
v___x_2030_ = lean_nat_add(v___x_2025_, v___x_2029_);
lean_dec(v___x_2025_);
v___x_2031_ = l_Nat_reprFast(v___x_2030_);
lean_dec(v___x_2030_);
v___x_2032_ = lean_string_append(v___x_2028_, v___x_2031_);
lean_dec_ref(v___x_2031_);
v___x_2033_ = lean_box(0);
v___x_2034_ = l_Lean_Name_str___override(v___x_2033_, v___x_2032_);
v___x_2035_ = l_Lean_Name_eraseMacroScopes(v_a_2027_);
lean_dec(v_a_2027_);
v___x_2036_ = l_Lean_Name_append(v___x_2034_, v___x_2035_);
v___x_2037_ = l_Lean_MVarId_setTag___redArg(v_mvarId_2022_, v___x_2036_, v___y_2015_);
if (lean_ptr_tag(v___x_2037_) == 0)
{
lean_object* v_a_2038_; size_t v___x_2039_; size_t v___x_2040_; lean_object* v___x_2041_; 
v_a_2038_ = lean_ctor_get(v___x_2037_, 0);
lean_inc(v_a_2038_);
lean_dec_ref_known(v___x_2037_, 1);
v___x_2039_ = ((size_t)1ULL);
v___x_2040_ = lean_usize_add(v_i_2012_, v___x_2039_);
v___x_2041_ = lean_array_uset(v_bs_x27_2024_, v_i_2012_, v_a_2038_);
v_i_2012_ = v___x_2040_;
v_bs_2013_ = v___x_2041_;
goto _start;
}
else
{
lean_object* v_a_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2050_; 
lean_dec_ref(v_bs_x27_2024_);
v_a_2043_ = lean_ctor_get(v___x_2037_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2050_ == 0)
{
v___x_2045_ = v___x_2037_;
v_isShared_2046_ = v_isSharedCheck_2050_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_a_2043_);
lean_dec(v___x_2037_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2050_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
lean_object* v___x_2048_; 
if (v_isShared_2046_ == 0)
{
v___x_2048_ = v___x_2045_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v_a_2043_);
v___x_2048_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
return v___x_2048_;
}
}
}
}
else
{
lean_object* v_a_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2058_; 
lean_dec(v___x_2025_);
lean_dec_ref(v_bs_x27_2024_);
lean_dec(v_mvarId_2022_);
v_a_2051_ = lean_ctor_get(v___x_2026_, 0);
v_isSharedCheck_2058_ = !lean_is_exclusive(v___x_2026_);
if (v_isSharedCheck_2058_ == 0)
{
v___x_2053_ = v___x_2026_;
v_isShared_2054_ = v_isSharedCheck_2058_;
goto v_resetjp_2052_;
}
else
{
lean_inc(v_a_2051_);
lean_dec(v___x_2026_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2058_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
lean_object* v___x_2056_; 
if (v_isShared_2054_ == 0)
{
v___x_2056_ = v___x_2053_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v_a_2051_);
v___x_2056_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
return v___x_2056_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg___boxed(lean_object* v_sz_2059_, lean_object* v_i_2060_, lean_object* v_bs_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
size_t v_sz_boxed_2067_; size_t v_i_boxed_2068_; lean_object* v_res_2069_; 
v_sz_boxed_2067_ = lean_unbox_usize(v_sz_2059_);
lean_dec(v_sz_2059_);
v_i_boxed_2068_ = lean_unbox_usize(v_i_2060_);
lean_dec(v_i_2060_);
v_res_2069_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(v_sz_boxed_2067_, v_i_boxed_2068_, v_bs_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec(v___y_2063_);
lean_dec_ref(v___y_2062_);
return v_res_2069_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(size_t v_sz_2071_, size_t v_i_2072_, lean_object* v_bs_2073_, lean_object* v___y_2074_){
_start:
{
uint8_t v___x_2076_; 
v___x_2076_ = lean_usize_dec_lt(v_i_2072_, v_sz_2071_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2077_; 
v___x_2077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2077_, 0, v_bs_2073_);
return v___x_2077_;
}
else
{
lean_object* v_v_2078_; lean_object* v___x_2079_; lean_object* v_bs_x27_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; 
v_v_2078_ = lean_array_uget(v_bs_2073_, v_i_2072_);
v___x_2079_ = lean_unsigned_to_nat(0u);
v_bs_x27_2080_ = lean_array_uset(v_bs_2073_, v_i_2072_, v___x_2079_);
v___x_2081_ = lean_usize_to_nat(v_i_2072_);
v___x_2082_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___closed__0));
v___x_2083_ = lean_unsigned_to_nat(1u);
v___x_2084_ = lean_nat_add(v___x_2081_, v___x_2083_);
lean_dec(v___x_2081_);
v___x_2085_ = l_Nat_reprFast(v___x_2084_);
lean_dec(v___x_2084_);
v___x_2086_ = lean_string_append(v___x_2082_, v___x_2085_);
lean_dec_ref(v___x_2085_);
v___x_2087_ = lean_box(0);
v___x_2088_ = l_Lean_Name_str___override(v___x_2087_, v___x_2086_);
v___x_2089_ = l_Lean_MVarId_setTag___redArg(v_v_2078_, v___x_2088_, v___y_2074_);
if (lean_ptr_tag(v___x_2089_) == 0)
{
lean_object* v_a_2090_; size_t v___x_2091_; size_t v___x_2092_; lean_object* v___x_2093_; 
v_a_2090_ = lean_ctor_get(v___x_2089_, 0);
lean_inc(v_a_2090_);
lean_dec_ref_known(v___x_2089_, 1);
v___x_2091_ = ((size_t)1ULL);
v___x_2092_ = lean_usize_add(v_i_2072_, v___x_2091_);
v___x_2093_ = lean_array_uset(v_bs_x27_2080_, v_i_2072_, v_a_2090_);
v_i_2072_ = v___x_2092_;
v_bs_2073_ = v___x_2093_;
goto _start;
}
else
{
lean_object* v_a_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2102_; 
lean_dec_ref(v_bs_x27_2080_);
v_a_2095_ = lean_ctor_get(v___x_2089_, 0);
v_isSharedCheck_2102_ = !lean_is_exclusive(v___x_2089_);
if (v_isSharedCheck_2102_ == 0)
{
v___x_2097_ = v___x_2089_;
v_isShared_2098_ = v_isSharedCheck_2102_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_a_2095_);
lean_dec(v___x_2089_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2102_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v___x_2100_; 
if (v_isShared_2098_ == 0)
{
v___x_2100_ = v___x_2097_;
goto v_reusejp_2099_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v_a_2095_);
v___x_2100_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2099_;
}
v_reusejp_2099_:
{
return v___x_2100_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg___boxed(lean_object* v_sz_2103_, lean_object* v_i_2104_, lean_object* v_bs_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
size_t v_sz_boxed_2108_; size_t v_i_boxed_2109_; lean_object* v_res_2110_; 
v_sz_boxed_2108_ = lean_unbox_usize(v_sz_2103_);
lean_dec(v_sz_2103_);
v_i_boxed_2109_ = lean_unbox_usize(v_i_2104_);
lean_dec(v_i_2104_);
v_res_2110_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(v_sz_boxed_2108_, v_i_boxed_2109_, v_bs_2105_, v___y_2106_);
lean_dec(v___y_2106_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(lean_object* v_as_2111_, size_t v_i_2112_, size_t v_stop_2113_, lean_object* v_b_2114_){
_start:
{
lean_object* v___y_2116_; uint8_t v___x_2120_; 
v___x_2120_ = lean_usize_dec_eq(v_i_2112_, v_stop_2113_);
if (v___x_2120_ == 0)
{
lean_object* v___x_2121_; uint8_t v_retired_2122_; 
v___x_2121_ = lean_array_uget_borrowed(v_as_2111_, v_i_2112_);
v_retired_2122_ = lean_ctor_get_uint8(v___x_2121_, sizeof(void*)*4);
if (v_retired_2122_ == 0)
{
lean_object* v_frameStx_2123_; lean_object* v___x_2124_; 
v_frameStx_2123_ = lean_ctor_get(v___x_2121_, 2);
lean_inc(v_frameStx_2123_);
v___x_2124_ = lean_array_push(v_b_2114_, v_frameStx_2123_);
v___y_2116_ = v___x_2124_;
goto v___jp_2115_;
}
else
{
v___y_2116_ = v_b_2114_;
goto v___jp_2115_;
}
}
else
{
return v_b_2114_;
}
v___jp_2115_:
{
size_t v___x_2117_; size_t v___x_2118_; 
v___x_2117_ = ((size_t)1ULL);
v___x_2118_ = lean_usize_add(v_i_2112_, v___x_2117_);
v_i_2112_ = v___x_2118_;
v_b_2114_ = v___y_2116_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2___boxed(lean_object* v_as_2125_, lean_object* v_i_2126_, lean_object* v_stop_2127_, lean_object* v_b_2128_){
_start:
{
size_t v_i_boxed_2129_; size_t v_stop_boxed_2130_; lean_object* v_res_2131_; 
v_i_boxed_2129_ = lean_unbox_usize(v_i_2126_);
lean_dec(v_i_2126_);
v_stop_boxed_2130_ = lean_unbox_usize(v_stop_2127_);
lean_dec(v_stop_2127_);
v_res_2131_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(v_as_2125_, v_i_boxed_2129_, v_stop_boxed_2130_, v_b_2128_);
lean_dec_ref(v_as_2125_);
return v_res_2131_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(lean_object* v_as_2132_, lean_object* v_start_2133_, lean_object* v_stop_2134_){
_start:
{
lean_object* v___x_2135_; uint8_t v___x_2136_; 
v___x_2135_ = ((lean_object*)(l_Lean_Elab_Tactic_VCGen_elabInvariant___closed__10));
v___x_2136_ = lean_nat_dec_lt(v_start_2133_, v_stop_2134_);
if (v___x_2136_ == 0)
{
return v___x_2135_;
}
else
{
lean_object* v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = lean_array_get_size(v_as_2132_);
v___x_2138_ = lean_nat_dec_le(v_stop_2134_, v___x_2137_);
if (v___x_2138_ == 0)
{
uint8_t v___x_2139_; 
v___x_2139_ = lean_nat_dec_lt(v_start_2133_, v___x_2137_);
if (v___x_2139_ == 0)
{
return v___x_2135_;
}
else
{
size_t v___x_2140_; size_t v___x_2141_; lean_object* v___x_2142_; 
v___x_2140_ = lean_usize_of_nat(v_start_2133_);
v___x_2141_ = lean_usize_of_nat(v___x_2137_);
v___x_2142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(v_as_2132_, v___x_2140_, v___x_2141_, v___x_2135_);
return v___x_2142_;
}
}
else
{
size_t v___x_2143_; size_t v___x_2144_; lean_object* v___x_2145_; 
v___x_2143_ = lean_usize_of_nat(v_start_2133_);
v___x_2144_ = lean_usize_of_nat(v_stop_2134_);
v___x_2145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2_spec__2(v_as_2132_, v___x_2143_, v___x_2144_, v___x_2135_);
return v___x_2145_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2___boxed(lean_object* v_as_2146_, lean_object* v_start_2147_, lean_object* v_stop_2148_){
_start:
{
lean_object* v_res_2149_; 
v_res_2149_ = l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(v_as_2146_, v_start_2147_, v_stop_2148_);
lean_dec(v_stop_2148_);
lean_dec(v_start_2147_);
lean_dec_ref(v_as_2146_);
return v_res_2149_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__0(void){
_start:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___x_2150_ = lean_box(0);
v___x_2151_ = lean_unsigned_to_nat(16u);
v___x_2152_ = lean_mk_array(v___x_2151_, v___x_2150_);
return v___x_2152_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__1(void){
_start:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2153_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__0, &l_Lean_Elab_Tactic_VCGen_run___closed__0_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__0);
v___x_2154_ = lean_unsigned_to_nat(0u);
v___x_2155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
lean_ctor_set(v___x_2155_, 1, v___x_2153_);
return v___x_2155_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__2(void){
_start:
{
lean_object* v___x_2156_; 
v___x_2156_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2156_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__3(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2157_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__2, &l_Lean_Elab_Tactic_VCGen_run___closed__2_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__2);
v___x_2158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2157_);
return v___x_2158_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_VCGen_run___closed__4(void){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2159_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__3, &l_Lean_Elab_Tactic_VCGen_run___closed__3_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__3);
v___x_2160_ = lean_unsigned_to_nat(0u);
v___x_2161_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2160_);
lean_ctor_set(v___x_2161_, 1, v___x_2159_);
lean_ctor_set(v___x_2161_, 2, v___x_2159_);
lean_ctor_set(v___x_2161_, 3, v___x_2159_);
return v___x_2161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run(lean_object* v_goal_2162_, lean_object* v_ctx_2163_, lean_object* v_scope_2164_, lean_object* v_stepLimit_x3f_2165_, lean_object* v_frameDB_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_){
_start:
{
lean_object* v___x_2177_; lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v_a_2181_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___y_2191_; 
v___x_2177_ = lean_unsigned_to_nat(0u);
v___x_2187_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__1, &l_Lean_Elab_Tactic_VCGen_run___closed__1_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__1);
v___x_2188_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Driver_0__Lean_Elab_Tactic_VCGen_handleInvariantSubgoals___closed__0));
v___x_2189_ = lean_obj_once(&l_Lean_Elab_Tactic_VCGen_run___closed__4, &l_Lean_Elab_Tactic_VCGen_run___closed__4_once, _init_l_Lean_Elab_Tactic_VCGen_run___closed__4);
if (!lean_is_scalar(v_stepLimit_x3f_2165_))
{
lean_object* v_val_2243_; lean_object* v___x_2245_; uint8_t v_isShared_2246_; uint8_t v_isSharedCheck_2250_; 
v_val_2243_ = lean_ctor_get(v_stepLimit_x3f_2165_, 0);
v_isSharedCheck_2250_ = !lean_is_exclusive(v_stepLimit_x3f_2165_);
if (v_isSharedCheck_2250_ == 0)
{
v___x_2245_ = v_stepLimit_x3f_2165_;
v_isShared_2246_ = v_isSharedCheck_2250_;
goto v_resetjp_2244_;
}
else
{
lean_inc(v_val_2243_);
lean_dec(v_stepLimit_x3f_2165_);
v___x_2245_ = lean_box(0);
v_isShared_2246_ = v_isSharedCheck_2250_;
goto v_resetjp_2244_;
}
v_resetjp_2244_:
{
lean_object* v___x_2248_; 
if (v_isShared_2246_ == 0)
{
lean_ctor_set_tag(v___x_2245_, 0);
v___x_2248_ = v___x_2245_;
goto v_reusejp_2247_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v_val_2243_);
v___x_2248_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2247_;
}
v_reusejp_2247_:
{
v___y_2191_ = v___x_2248_;
goto v___jp_2190_;
}
}
}
else
{
lean_object* v___x_2242_; 
v___x_2242_ = lean_box(1);
v___y_2191_ = v___x_2242_;
goto v___jp_2190_;
}
v___jp_2178_:
{
lean_object* v_entries_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
v_entries_2182_ = lean_ctor_get(v___y_2179_, 1);
lean_inc_ref(v_entries_2182_);
lean_dec_ref(v___y_2179_);
v___x_2183_ = lean_array_get_size(v_entries_2182_);
v___x_2184_ = l_Array_filterMapM___at___00Lean_Elab_Tactic_VCGen_run_spec__2(v_entries_2182_, v___x_2177_, v___x_2183_);
lean_dec_ref(v_entries_2182_);
v___x_2185_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2185_, 0, v___y_2180_);
lean_ctor_set(v___x_2185_, 1, v_a_2181_);
lean_ctor_set(v___x_2185_, 2, v___x_2184_);
v___x_2186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2185_);
return v___x_2186_;
}
v___jp_2190_:
{
lean_object* v_initState_2192_; lean_object* v___f_2193_; lean_object* v___x_2194_; 
v_initState_2192_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_initState_2192_, 0, v___x_2187_);
lean_ctor_set(v_initState_2192_, 1, v___x_2187_);
lean_ctor_set(v_initState_2192_, 2, v___x_2187_);
lean_ctor_set(v_initState_2192_, 3, v___x_2187_);
lean_ctor_set(v_initState_2192_, 4, v___x_2187_);
lean_ctor_set(v_initState_2192_, 5, v___x_2187_);
lean_ctor_set(v_initState_2192_, 6, v_frameDB_2166_);
lean_ctor_set(v_initState_2192_, 7, v___x_2188_);
lean_ctor_set(v_initState_2192_, 8, v___x_2188_);
lean_ctor_set(v_initState_2192_, 9, v___x_2189_);
lean_ctor_set(v_initState_2192_, 10, v___y_2191_);
lean_ctor_set(v_initState_2192_, 11, v___x_2187_);
v___f_2193_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_VCGen_run___lam__0___boxed), 14, 4);
lean_closure_set(v___f_2193_, 0, v_initState_2192_);
lean_closure_set(v___f_2193_, 1, v_scope_2164_);
lean_closure_set(v___f_2193_, 2, v_goal_2162_);
lean_closure_set(v___f_2193_, 3, v_ctx_2163_);
v___x_2194_ = l_Lean_Meta_Sym_withoutFoldProjsCheck___at___00Lean_Elab_Tactic_VCGen_run_spec__1___redArg(v___f_2193_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_);
if (lean_ptr_tag(v___x_2194_) == 0)
{
lean_object* v_a_2195_; lean_object* v_snd_2196_; lean_object* v_frameDB_2197_; lean_object* v_invariants_2198_; lean_object* v_vcs_2199_; size_t v_sz_2200_; size_t v___x_2201_; lean_object* v___x_2202_; 
v_a_2195_ = lean_ctor_get(v___x_2194_, 0);
lean_inc(v_a_2195_);
lean_dec_ref_known(v___x_2194_, 1);
v_snd_2196_ = lean_ctor_get(v_a_2195_, 1);
lean_inc(v_snd_2196_);
lean_dec(v_a_2195_);
v_frameDB_2197_ = lean_ctor_get(v_snd_2196_, 6);
lean_inc_ref(v_frameDB_2197_);
v_invariants_2198_ = lean_ctor_get(v_snd_2196_, 7);
lean_inc_ref_n(v_invariants_2198_, 2);
v_vcs_2199_ = lean_ctor_get(v_snd_2196_, 8);
lean_inc_ref(v_vcs_2199_);
lean_dec(v_snd_2196_);
v_sz_2200_ = lean_array_size(v_invariants_2198_);
v___x_2201_ = ((size_t)0ULL);
v___x_2202_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(v_sz_2200_, v___x_2201_, v_invariants_2198_, v_a_2173_);
if (lean_ptr_tag(v___x_2202_) == 0)
{
size_t v_sz_2203_; lean_object* v___x_2204_; 
lean_dec_ref_known(v___x_2202_, 1);
v_sz_2203_ = lean_array_size(v_vcs_2199_);
lean_inc_ref(v_vcs_2199_);
v___x_2204_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(v_sz_2203_, v___x_2201_, v_vcs_2199_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_);
if (lean_ptr_tag(v___x_2204_) == 0)
{
lean_object* v___x_2205_; uint8_t v___x_2206_; 
lean_dec_ref_known(v___x_2204_, 1);
v___x_2205_ = lean_array_get_size(v_vcs_2199_);
v___x_2206_ = lean_nat_dec_lt(v___x_2177_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_dec_ref(v_vcs_2199_);
v___y_2179_ = v_frameDB_2197_;
v___y_2180_ = v_invariants_2198_;
v_a_2181_ = v___x_2188_;
goto v___jp_2178_;
}
else
{
size_t v___x_2207_; lean_object* v___x_2208_; 
v___x_2207_ = lean_usize_of_nat(v___x_2205_);
v___x_2208_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_VCGen_run_spec__5(v_vcs_2199_, v___x_2201_, v___x_2207_, v___x_2188_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_);
lean_dec_ref(v_vcs_2199_);
if (lean_ptr_tag(v___x_2208_) == 0)
{
lean_object* v_a_2209_; 
v_a_2209_ = lean_ctor_get(v___x_2208_, 0);
lean_inc(v_a_2209_);
lean_dec_ref_known(v___x_2208_, 1);
v___y_2179_ = v_frameDB_2197_;
v___y_2180_ = v_invariants_2198_;
v_a_2181_ = v_a_2209_;
goto v___jp_2178_;
}
else
{
lean_object* v_a_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2217_; 
lean_dec_ref(v_invariants_2198_);
lean_dec_ref(v_frameDB_2197_);
v_a_2210_ = lean_ctor_get(v___x_2208_, 0);
v_isSharedCheck_2217_ = !lean_is_exclusive(v___x_2208_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2212_ = v___x_2208_;
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_a_2210_);
lean_dec(v___x_2208_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_a_2210_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
}
}
else
{
lean_object* v_a_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2225_; 
lean_dec_ref(v_vcs_2199_);
lean_dec_ref(v_invariants_2198_);
lean_dec_ref(v_frameDB_2197_);
v_a_2218_ = lean_ctor_get(v___x_2204_, 0);
v_isSharedCheck_2225_ = !lean_is_exclusive(v___x_2204_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2220_ = v___x_2204_;
v_isShared_2221_ = v_isSharedCheck_2225_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_a_2218_);
lean_dec(v___x_2204_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2225_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v___x_2223_; 
if (v_isShared_2221_ == 0)
{
v___x_2223_ = v___x_2220_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v_a_2218_);
v___x_2223_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
return v___x_2223_;
}
}
}
}
else
{
lean_object* v_a_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2233_; 
lean_dec_ref(v_vcs_2199_);
lean_dec_ref(v_invariants_2198_);
lean_dec_ref(v_frameDB_2197_);
v_a_2226_ = lean_ctor_get(v___x_2202_, 0);
v_isSharedCheck_2233_ = !lean_is_exclusive(v___x_2202_);
if (v_isSharedCheck_2233_ == 0)
{
v___x_2228_ = v___x_2202_;
v_isShared_2229_ = v_isSharedCheck_2233_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_a_2226_);
lean_dec(v___x_2202_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2233_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v___x_2231_; 
if (v_isShared_2229_ == 0)
{
v___x_2231_ = v___x_2228_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v_a_2226_);
v___x_2231_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
return v___x_2231_;
}
}
}
}
else
{
lean_object* v_a_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2241_; 
v_a_2234_ = lean_ctor_get(v___x_2194_, 0);
v_isSharedCheck_2241_ = !lean_is_exclusive(v___x_2194_);
if (v_isSharedCheck_2241_ == 0)
{
v___x_2236_ = v___x_2194_;
v_isShared_2237_ = v_isSharedCheck_2241_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_a_2234_);
lean_dec(v___x_2194_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2241_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2239_; 
if (v_isShared_2237_ == 0)
{
v___x_2239_ = v___x_2236_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v_a_2234_);
v___x_2239_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
return v___x_2239_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_run___boxed(lean_object* v_goal_2251_, lean_object* v_ctx_2252_, lean_object* v_scope_2253_, lean_object* v_stepLimit_x3f_2254_, lean_object* v_frameDB_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v_res_2266_; 
v_res_2266_ = l_Lean_Elab_Tactic_VCGen_run(v_goal_2251_, v_ctx_2252_, v_scope_2253_, v_stepLimit_x3f_2254_, v_frameDB_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
lean_dec(v_a_2264_);
lean_dec_ref(v_a_2263_);
lean_dec(v_a_2262_);
lean_dec_ref(v_a_2261_);
lean_dec(v_a_2260_);
lean_dec_ref(v_a_2259_);
lean_dec(v_a_2258_);
lean_dec_ref(v_a_2257_);
lean_dec(v_a_2256_);
return v_res_2266_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0(lean_object* v_mvarId_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___redArg(v_mvarId_2267_, v___y_2274_);
return v___x_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0___boxed(lean_object* v_mvarId_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v_res_2290_; 
v_res_2290_ = l_Lean_MVarId_isAssigned___at___00Lean_Elab_Tactic_VCGen_run_spec__0(v_mvarId_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_);
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
lean_dec(v___y_2280_);
lean_dec(v_mvarId_2279_);
return v_res_2290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3(lean_object* v_as_2291_, size_t v_sz_2292_, size_t v_i_2293_, lean_object* v_bs_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_){
_start:
{
lean_object* v___x_2305_; 
v___x_2305_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___redArg(v_sz_2292_, v_i_2293_, v_bs_2294_, v___y_2301_);
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3___boxed(lean_object* v_as_2306_, lean_object* v_sz_2307_, lean_object* v_i_2308_, lean_object* v_bs_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_){
_start:
{
size_t v_sz_boxed_2320_; size_t v_i_boxed_2321_; lean_object* v_res_2322_; 
v_sz_boxed_2320_ = lean_unbox_usize(v_sz_2307_);
lean_dec(v_sz_2307_);
v_i_boxed_2321_ = lean_unbox_usize(v_i_2308_);
lean_dec(v_i_2308_);
v_res_2322_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__3(v_as_2306_, v_sz_boxed_2320_, v_i_boxed_2321_, v_bs_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_);
lean_dec(v___y_2318_);
lean_dec_ref(v___y_2317_);
lean_dec(v___y_2316_);
lean_dec_ref(v___y_2315_);
lean_dec(v___y_2314_);
lean_dec_ref(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec_ref(v___y_2311_);
lean_dec(v___y_2310_);
lean_dec_ref(v_as_2306_);
return v_res_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4(lean_object* v_as_2323_, size_t v_sz_2324_, size_t v_i_2325_, lean_object* v_bs_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_){
_start:
{
lean_object* v___x_2337_; 
v___x_2337_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___redArg(v_sz_2324_, v_i_2325_, v_bs_2326_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_);
return v___x_2337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4___boxed(lean_object* v_as_2338_, lean_object* v_sz_2339_, lean_object* v_i_2340_, lean_object* v_bs_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_){
_start:
{
size_t v_sz_boxed_2352_; size_t v_i_boxed_2353_; lean_object* v_res_2354_; 
v_sz_boxed_2352_ = lean_unbox_usize(v_sz_2339_);
lean_dec(v_sz_2339_);
v_i_boxed_2353_ = lean_unbox_usize(v_i_2340_);
lean_dec(v_i_2340_);
v_res_2354_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_VCGen_run_spec__4(v_as_2338_, v_sz_boxed_2352_, v_i_boxed_2353_, v_bs_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_);
lean_dec(v___y_2350_);
lean_dec_ref(v___y_2349_);
lean_dec(v___y_2348_);
lean_dec_ref(v___y_2347_);
lean_dec(v___y_2346_);
lean_dec_ref(v___y_2345_);
lean_dec(v___y_2344_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2342_);
lean_dec_ref(v_as_2338_);
return v_res_2354_;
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
