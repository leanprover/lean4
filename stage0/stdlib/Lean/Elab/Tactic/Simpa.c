// Lean compiler output
// Module: Lean.Elab.Tactic.Simpa
// Imports: public import Lean.Meta.Tactic.TryThis public import Lean.Elab.Tactic.Simp public import Lean.Elab.App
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
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_mkArray3___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getSimpTheorems___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_instInhabitedTacticM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray2___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_unsetTrailing(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkSimpOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Context_setFailIfUnchanged(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_mkInitialTacticInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Meta_simpGoal(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_rename(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_filterOldMVars___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_logUnassignedAndAbort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_pushGoal___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_closeMainGoal___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_throwTypeMismatchError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_note(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_isValidTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabTerm(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvar___override(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
struct lean_results_1 l_Lean_MVarId_assumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Simp_DischargeWrapper_with___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tactic_simp_trace;
lean_object* l_Lean_Elab_Tactic_mkSimpContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Context_setAutoUnfold(lean_object*);
lean_object* l_Lean_Elab_Tactic_withSimpDiagnostics___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_focus___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__0_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__0_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__0_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__1_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "unnecessarySimpa"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__1_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__1_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__2_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__0_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__2_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__2_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__1_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(182, 23, 154, 96, 189, 166, 9, 1)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__2_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__2_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__3_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "enable the 'unnecessary simpa' linter"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__3_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__3_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__4_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__3_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__4_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__4_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__0_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(219, 182, 224, 198, 198, 122, 225, 30)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__1_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(171, 130, 7, 230, 108, 210, 159, 46)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_linter_unnecessarySimpa;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "`simp` already closes the goal"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__2_value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Use `simp` instead of `simpa`:"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__4_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_instInhabitedTacticM___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "only"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "simpAutoUnfold"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "simp!"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "simp\?"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "simpTraceArgsRest"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__11_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "simpArgs"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tacticSimp\?!_"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__13_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simp\?!"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__14 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Type mismatch: After simplification, term"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19_spec__23___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0_value;
static const lean_ctor_object l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__1 = (const lean_object*)&l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__0;
static lean_once_cell_t l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "locationHyp"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "at"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Occurs check failed: Expression"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__6;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "\ncontains the goal "};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__8;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "this"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__9_value),LEAN_SCALAR_PTR_LITERAL(38, 116, 214, 236, 212, 160, 188, 150)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__0;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Elab.Tactic.Simpa"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Elab.Tactic.Simpa.0.Lean.Elab.Tactic.Simpa.evalSimpaCore"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__4;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "using"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "using!"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "simpaUsingBang"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "simpaUsingBangArgsRest"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "!"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__9 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__9_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tacticSimpa!_"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__10 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simpa!"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__11 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12;
static const lean_closure_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_getSimpTheorems___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__13 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__13_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___boxed(lean_object**);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "simpa"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(197, 186, 141, 63, 66, 208, 56, 113)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(158, 198, 190, 154, 66, 126, 242, 208)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "simpaArgsRest"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 133, 181, 17, 86, 74, 251, 208)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__7_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19_spec__23(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Simpa_evalSimpa(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpa___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Simpa"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "evalSimpa"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 230, 37, 137, 25, 71, 189, 138)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(228, 111, 162, 89, 60, 103, 42, 221)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(31) << 1) | 1)),((lean_object*)(((size_t)(43) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(90) << 1) | 1)),((lean_object*)(((size_t)(33) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__0_value),((lean_object*)(((size_t)(43) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__1_value),((lean_object*)(((size_t)(33) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(31) << 1) | 1)),((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(31) << 1) | 1)),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__3_value),((lean_object*)(((size_t)(47) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__4_value),((lean_object*)(((size_t)(56) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___boxed(lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___boxed(lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__7_value),LEAN_SCALAR_PTR_LITERAL(207, 241, 251, 37, 131, 174, 231, 55)}};
static const lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__8_value),LEAN_SCALAR_PTR_LITERAL(8, 141, 117, 125, 176, 67, 228, 117)}};
static const lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "evalSimpaUsingBang"};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_1),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 230, 37, 137, 25, 71, 189, 138)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(114, 14, 13, 235, 216, 153, 126, 237)}};
static const lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__2_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_));
v___x_39_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__4_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_));
v___x_40_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__6_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4__spec__0(v___x_38_, v___x_39_, v___x_40_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4____boxed(lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_();
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
return v_res_44_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa(lean_object* v_o_45_){
_start:
{
lean_object* v___x_46_; uint8_t v___x_47_; 
v___x_46_ = l_Lean_linter_unnecessarySimpa;
v___x_47_ = l_Lean_Linter_getLinterValue(v___x_46_, v_o_45_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa___boxed(lean_object* v_o_48_){
_start:
{
uint8_t v_res_49_; lean_object* v_r_50_; 
v_res_49_ = l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa(v_o_48_);
lean_dec_ref(v_o_48_);
v_r_50_ = lean_box(v_res_49_);
return v_r_50_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3(lean_object* v_opts_51_, lean_object* v_opt_52_){
_start:
{
lean_object* v_name_53_; lean_object* v_defValue_54_; lean_object* v_map_55_; lean_object* v___x_56_; 
v_name_53_ = lean_ctor_get(v_opt_52_, 0);
v_defValue_54_ = lean_ctor_get(v_opt_52_, 1);
v_map_55_ = lean_ctor_get(v_opts_51_, 0);
v___x_56_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_55_, v_name_53_);
if (!lean_is_scalar(v___x_56_))
{
lean_object* v_val_58_; 
v_val_58_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_val_58_);
lean_dec_ref_known(v___x_56_, 1);
if (lean_obj_tag(v_val_58_) == 1)
{
uint8_t v_v_59_; 
v_v_59_ = lean_ctor_get_uint8(v_val_58_, 0);
lean_dec_ref_known(v_val_58_, 0);
return v_v_59_;
}
else
{
uint8_t v___x_60_; 
lean_dec(v_val_58_);
v___x_60_ = lean_unbox(v_defValue_54_);
return v___x_60_;
}
}
else
{
uint8_t v___x_57_; 
v___x_57_ = lean_unbox(v_defValue_54_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_61_, lean_object* v_opt_62_){
_start:
{
uint8_t v_res_63_; lean_object* v_r_64_; 
v_res_63_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3(v_opts_61_, v_opt_62_);
lean_dec_ref(v_opt_62_);
lean_dec_ref(v_opts_61_);
v_r_64_ = lean_box(v_res_63_);
return v_r_64_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t v_suppressElabErrors_73_, lean_object* v_x_74_){
_start:
{
if (lean_obj_tag(v_x_74_) == 1)
{
lean_object* v_pre_75_; 
v_pre_75_ = lean_ctor_get(v_x_74_, 0);
switch(lean_obj_tag(v_pre_75_))
{
case 1:
{
lean_object* v_pre_76_; 
v_pre_76_ = lean_ctor_get(v_pre_75_, 0);
switch(lean_obj_tag(v_pre_76_))
{
case 0:
{
lean_object* v_str_77_; lean_object* v_str_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v_str_77_ = lean_ctor_get(v_x_74_, 1);
v_str_78_ = lean_ctor_get(v_pre_75_, 1);
v___x_79_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__0));
v___x_80_ = lean_string_dec_eq(v_str_78_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_81_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1));
v___x_82_ = lean_string_dec_eq(v_str_78_, v___x_81_);
if (v___x_82_ == 0)
{
return v___x_82_;
}
else
{
lean_object* v___x_83_; uint8_t v___x_84_; 
v___x_83_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__2));
v___x_84_ = lean_string_dec_eq(v_str_77_, v___x_83_);
if (v___x_84_ == 0)
{
return v___x_84_;
}
else
{
return v_suppressElabErrors_73_;
}
}
}
else
{
lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_85_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__3));
v___x_86_ = lean_string_dec_eq(v_str_77_, v___x_85_);
if (v___x_86_ == 0)
{
return v___x_86_;
}
else
{
return v_suppressElabErrors_73_;
}
}
}
case 1:
{
lean_object* v_pre_87_; 
v_pre_87_ = lean_ctor_get(v_pre_76_, 0);
if (lean_obj_tag(v_pre_87_) == 0)
{
lean_object* v_str_88_; lean_object* v_str_89_; lean_object* v_str_90_; lean_object* v___x_91_; uint8_t v___x_92_; 
v_str_88_ = lean_ctor_get(v_x_74_, 1);
v_str_89_ = lean_ctor_get(v_pre_75_, 1);
v_str_90_ = lean_ctor_get(v_pre_76_, 1);
v___x_91_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__4));
v___x_92_ = lean_string_dec_eq(v_str_90_, v___x_91_);
if (v___x_92_ == 0)
{
return v___x_92_;
}
else
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__5));
v___x_94_ = lean_string_dec_eq(v_str_89_, v___x_93_);
if (v___x_94_ == 0)
{
return v___x_94_;
}
else
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__6));
v___x_96_ = lean_string_dec_eq(v_str_88_, v___x_95_);
if (v___x_96_ == 0)
{
return v___x_96_;
}
else
{
return v_suppressElabErrors_73_;
}
}
}
}
else
{
uint8_t v___x_97_; 
v___x_97_ = 0;
return v___x_97_;
}
}
default: 
{
uint8_t v___x_98_; 
v___x_98_ = 0;
return v___x_98_;
}
}
}
case 0:
{
lean_object* v_str_99_; lean_object* v___x_100_; uint8_t v___x_101_; 
v_str_99_ = lean_ctor_get(v_x_74_, 1);
v___x_100_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__7));
v___x_101_ = lean_string_dec_eq(v_str_99_, v___x_100_);
if (v___x_101_ == 0)
{
return v___x_101_;
}
else
{
return v_suppressElabErrors_73_;
}
}
default: 
{
uint8_t v___x_102_; 
v___x_102_ = 0;
return v___x_102_;
}
}
}
else
{
uint8_t v___x_103_; 
v___x_103_ = 0;
return v___x_103_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_104_, lean_object* v_x_105_){
_start:
{
uint8_t v_suppressElabErrors_boxed_106_; uint8_t v_res_107_; lean_object* v_r_108_; 
v_suppressElabErrors_boxed_106_ = lean_unbox(v_suppressElabErrors_104_);
v_res_107_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0(v_suppressElabErrors_boxed_106_, v_x_105_);
lean_dec(v_x_105_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
lean_object* v___x_115_; lean_object* v_env_116_; uint8_t v___x_117_; lean_object* v_env_118_; lean_object* v___x_119_; lean_object* v_toCold_120_; lean_object* v_mctx_121_; lean_object* v_lctx_122_; lean_object* v_options_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v_tag_126_; 
v___x_115_ = lean_st_ref_get(v___y_113_);
v_env_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc_ref(v_env_116_);
lean_dec(v___x_115_);
v___x_117_ = 0;
v_env_118_ = l_Lean_Environment_setRecordingDeps(v_env_116_, v___x_117_);
v___x_119_ = lean_st_ref_get(v___y_111_);
v_toCold_120_ = lean_ctor_get(v___y_112_, 0);
v_mctx_121_ = lean_ctor_get(v___x_119_, 0);
lean_inc_ref(v_mctx_121_);
lean_dec(v___x_119_);
v_lctx_122_ = lean_ctor_get(v___y_110_, 2);
v_options_123_ = lean_ctor_get(v_toCold_120_, 2);
lean_inc_ref(v_options_123_);
lean_inc_ref(v_lctx_122_);
v___x_124_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_124_, 0, v_env_118_);
lean_ctor_set(v___x_124_, 1, v_mctx_121_);
lean_ctor_set(v___x_124_, 2, v_lctx_122_);
lean_ctor_set(v___x_124_, 3, v_options_123_);
v___x_125_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v_msgData_109_);
v_tag_126_ = 0;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v_res_133_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2(v_msgData_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
v_res_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_133_, 0, _res.v0);
}
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_133_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_135_, lean_object* v_msgData_136_, uint8_t v_severity_137_, uint8_t v_isSilent_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
lean_object* v___y_145_; lean_object* v___y_146_; uint8_t v___y_147_; uint8_t v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v_toCold_152_; lean_object* v___y_153_; lean_object* v___y_182_; lean_object* v___y_183_; uint8_t v___y_184_; uint8_t v___y_185_; uint8_t v___y_186_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_203_; uint8_t v___y_204_; lean_object* v___y_205_; uint8_t v___y_206_; uint8_t v___y_207_; lean_object* v___y_208_; lean_object* v___y_209_; uint8_t v___y_213_; uint8_t v___y_214_; uint8_t v___x_224_; uint8_t v___y_226_; uint8_t v___x_232_; 
v___x_224_ = 2;
v___x_232_ = l_Lean_instBEqMessageSeverity_beq(v_severity_137_, v___x_224_);
if (v___x_232_ == 0)
{
v___y_226_ = v___x_232_;
goto v___jp_225_;
}
else
{
uint8_t v___x_233_; 
lean_inc_ref(v_msgData_136_);
v___x_233_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_136_);
if (v___x_233_ == 0)
{
v___y_226_ = v___x_233_;
goto v___jp_225_;
}
else
{
lean_object* v___x_234_; uint8_t v_tag_235_; 
lean_dec_ref(v_msgData_136_);
v___x_234_ = lean_box(0);
v_tag_235_ = 0;
struct lean_results_1 _res = {v___x_234_, v_tag_235_};
return _res;
}
}
v___jp_144_:
{
lean_object* v_currNamespace_154_; lean_object* v_openDecls_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v_env_160_; lean_object* v_nextMacroScope_161_; lean_object* v_ngen_162_; lean_object* v_auxDeclNGen_163_; lean_object* v_traceState_164_; lean_object* v_cache_165_; lean_object* v_recordedDeps_166_; lean_object* v_messages_167_; lean_object* v_infoState_168_; lean_object* v_snapshotTasks_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_180_; 
v_currNamespace_154_ = lean_ctor_get(v_toCold_152_, 4);
v_openDecls_155_ = lean_ctor_get(v_toCold_152_, 5);
lean_inc(v_openDecls_155_);
lean_inc(v_currNamespace_154_);
v___x_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_156_, 0, v_currNamespace_154_);
lean_ctor_set(v___x_156_, 1, v_openDecls_155_);
v___x_157_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v___y_149_);
lean_inc_ref(v___y_150_);
lean_inc_ref(v___y_145_);
v___x_158_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_158_, 0, v___y_145_);
lean_ctor_set(v___x_158_, 1, v___y_146_);
lean_ctor_set(v___x_158_, 2, v___y_151_);
lean_ctor_set(v___x_158_, 3, v___y_150_);
lean_ctor_set(v___x_158_, 4, v___x_157_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5, v___y_148_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5 + 1, v___y_147_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5 + 2, v_isSilent_138_);
v___x_159_ = lean_st_ref_take(v___y_153_);
v_env_160_ = lean_ctor_get(v___x_159_, 0);
v_nextMacroScope_161_ = lean_ctor_get(v___x_159_, 1);
v_ngen_162_ = lean_ctor_get(v___x_159_, 2);
v_auxDeclNGen_163_ = lean_ctor_get(v___x_159_, 3);
v_traceState_164_ = lean_ctor_get(v___x_159_, 4);
v_cache_165_ = lean_ctor_get(v___x_159_, 5);
v_recordedDeps_166_ = lean_ctor_get(v___x_159_, 6);
v_messages_167_ = lean_ctor_get(v___x_159_, 7);
v_infoState_168_ = lean_ctor_get(v___x_159_, 8);
v_snapshotTasks_169_ = lean_ctor_get(v___x_159_, 9);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_159_);
if (v_isSharedCheck_180_ == 0)
{
v___x_171_ = v___x_159_;
v_isShared_172_ = v_isSharedCheck_180_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_snapshotTasks_169_);
lean_inc(v_infoState_168_);
lean_inc(v_messages_167_);
lean_inc(v_recordedDeps_166_);
lean_inc(v_cache_165_);
lean_inc(v_traceState_164_);
lean_inc(v_auxDeclNGen_163_);
lean_inc(v_ngen_162_);
lean_inc(v_nextMacroScope_161_);
lean_inc(v_env_160_);
lean_dec(v___x_159_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_180_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_173_ = lean_box(0);
v___x_174_ = l_Lean_MessageLog_add(v___x_158_, v_messages_167_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 7, v___x_174_);
v___x_176_ = v___x_171_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_env_160_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_nextMacroScope_161_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v_ngen_162_);
lean_ctor_set(v_reuseFailAlloc_179_, 3, v_auxDeclNGen_163_);
lean_ctor_set(v_reuseFailAlloc_179_, 4, v_traceState_164_);
lean_ctor_set(v_reuseFailAlloc_179_, 5, v_cache_165_);
lean_ctor_set(v_reuseFailAlloc_179_, 6, v_recordedDeps_166_);
lean_ctor_set(v_reuseFailAlloc_179_, 7, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_179_, 8, v_infoState_168_);
lean_ctor_set(v_reuseFailAlloc_179_, 9, v_snapshotTasks_169_);
v___x_176_ = v_reuseFailAlloc_179_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; uint8_t v_tag_178_; 
v___x_177_ = lean_st_ref_put(v___y_153_, v___x_176_);
v_tag_178_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_178_};
return _res;
}
}
}
v___jp_181_:
{
lean_object* v_fileName_190_; lean_object* v_fileMap_191_; lean_object* v___x_192_; lean_object* v___y_193_; uint8_t v___y_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v_fileName_190_ = lean_ctor_get(v___y_188_, 0);
v_fileMap_191_ = lean_ctor_get(v___y_188_, 1);
v___x_192_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_136_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2(v___x_192_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_191_, 2);
v___x_195_ = l_Lean_FileMap_toPosition(v_fileMap_191_, v___y_187_);
lean_dec(v___y_187_);
v___x_196_ = l_Lean_FileMap_toPosition(v_fileMap_191_, v___y_189_);
lean_dec(v___y_189_);
v___x_197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
v___x_198_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___closed__0));
if (v___y_186_ == 0)
{
lean_dec_ref(v___y_182_);
v___y_145_ = v_fileName_190_;
v___y_146_ = v___x_195_;
v___y_147_ = v___y_184_;
v___y_148_ = v___y_185_;
v___y_149_ = v___y_193_;
v___y_150_ = v___x_198_;
v___y_151_ = v___x_197_;
v_toCold_152_ = v___y_183_;
v___y_153_ = v___y_142_;
goto v___jp_144_;
}
else
{
uint8_t v___x_199_; 
lean_inc(v___y_193_);
v___x_199_ = l_Lean_MessageData_hasTag(v___y_182_, v___y_193_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; uint8_t v_tag_201_; 
lean_dec_ref_known(v___x_197_, 1);
lean_dec_ref(v___x_195_);
lean_dec(v___y_193_);
v___x_200_ = lean_box(0);
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_201_};
return _res;
}
else
{
v___y_145_ = v_fileName_190_;
v___y_146_ = v___x_195_;
v___y_147_ = v___y_184_;
v___y_148_ = v___y_185_;
v___y_149_ = v___y_193_;
v___y_150_ = v___x_198_;
v___y_151_ = v___x_197_;
v_toCold_152_ = v___y_183_;
v___y_153_ = v___y_142_;
goto v___jp_144_;
}
}
}
v___jp_202_:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_Syntax_getTailPos_x3f(v___y_208_, v___y_207_);
lean_dec(v___y_208_);
if (!lean_is_scalar(v___x_210_))
{
lean_object* v_val_211_; 
v_val_211_ = lean_ctor_get(v___x_210_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v___x_210_, 1);
v___y_182_ = v___y_203_;
v___y_183_ = v___y_205_;
v___y_184_ = v___y_206_;
v___y_185_ = v___y_207_;
v___y_186_ = v___y_204_;
v___y_187_ = v___y_209_;
v___y_188_ = v___y_205_;
v___y_189_ = v_val_211_;
goto v___jp_181_;
}
else
{
lean_inc(v___y_209_);
v___y_182_ = v___y_203_;
v___y_183_ = v___y_205_;
v___y_184_ = v___y_206_;
v___y_185_ = v___y_207_;
v___y_186_ = v___y_204_;
v___y_187_ = v___y_209_;
v___y_188_ = v___y_205_;
v___y_189_ = v___y_209_;
goto v___jp_181_;
}
}
v___jp_212_:
{
lean_object* v_toCold_215_; lean_object* v_ref_216_; uint8_t v_suppressElabErrors_217_; lean_object* v___x_218_; lean_object* v___f_219_; lean_object* v_ref_220_; lean_object* v___x_221_; 
v_toCold_215_ = lean_ctor_get(v___y_141_, 0);
v_ref_216_ = lean_ctor_get(v___y_141_, 2);
v_suppressElabErrors_217_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*3 + 2);
v___x_218_ = lean_box(v_suppressElabErrors_217_);
v___f_219_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_219_, 0, v___x_218_);
v_ref_220_ = l_Lean_replaceRef(v_ref_135_, v_ref_216_);
v___x_221_ = l_Lean_Syntax_getPos_x3f(v_ref_220_, v___y_213_);
if (!lean_is_scalar(v___x_221_))
{
lean_object* v_val_223_; 
v_val_223_ = lean_ctor_get(v___x_221_, 0);
lean_inc(v_val_223_);
lean_dec_ref_known(v___x_221_, 1);
v___y_203_ = v___f_219_;
v___y_204_ = v_suppressElabErrors_217_;
v___y_205_ = v_toCold_215_;
v___y_206_ = v___y_214_;
v___y_207_ = v___y_213_;
v___y_208_ = v_ref_220_;
v___y_209_ = v_val_223_;
goto v___jp_202_;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = lean_unsigned_to_nat(0u);
v___y_203_ = v___f_219_;
v___y_204_ = v_suppressElabErrors_217_;
v___y_205_ = v_toCold_215_;
v___y_206_ = v___y_214_;
v___y_207_ = v___y_213_;
v___y_208_ = v_ref_220_;
v___y_209_ = v___x_222_;
goto v___jp_202_;
}
}
v___jp_225_:
{
uint8_t v___x_227_; uint8_t v___x_228_; 
v___x_227_ = 1;
v___x_228_ = l_Lean_instBEqMessageSeverity_beq(v_severity_137_, v___x_227_);
if (v___x_228_ == 0)
{
v___y_213_ = v___y_226_;
v___y_214_ = v_severity_137_;
goto v___jp_212_;
}
else
{
lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_229_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_141_);
v___x_230_ = l_Lean_warningAsError;
v___x_231_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3(v___x_229_, v___x_230_);
lean_dec_ref(v___x_229_);
if (v___x_231_ == 0)
{
v___y_213_ = v___y_226_;
v___y_214_ = v_severity_137_;
goto v___jp_212_;
}
else
{
v___y_213_ = v___y_226_;
v___y_214_ = v___x_224_;
goto v___jp_212_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_236_, lean_object* v_msgData_237_, lean_object* v_severity_238_, lean_object* v_isSilent_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
uint8_t v_severity_boxed_245_; uint8_t v_isSilent_boxed_246_; lean_object* v_res_247_; 
v_severity_boxed_245_ = lean_unbox(v_severity_238_);
v_isSilent_boxed_246_ = lean_unbox(v_isSilent_239_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg(v_ref_236_, v_msgData_237_, v_severity_boxed_245_, v_isSilent_boxed_246_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v_ref_236_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0(lean_object* v_ref_248_, lean_object* v_msgData_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
uint8_t v___x_259_; uint8_t v___x_260_; 
v___x_259_ = 1;
v___x_260_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg(v_ref_248_, v_msgData_249_, v___x_259_, v___x_260_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0___boxed(lean_object* v_ref_263_, lean_object* v_msgData_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_){
_start:
{
lean_object* v_res_274_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0(v_ref_263_, v_msgData_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v_res_274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_274_, 0, _res.v0);
}
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
lean_dec(v_ref_263_);
return v_res_274_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__1(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__0));
v___x_277_ = l_Lean_stringToMessageData(v___x_276_);
return v___x_277_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__3(void){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__2));
v___x_280_ = l_Lean_stringToMessageData(v___x_279_);
return v___x_280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0(lean_object* v_linterOption_281_, lean_object* v_stx_282_, lean_object* v_msg_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_name_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_312_; 
v_name_293_ = lean_ctor_get(v_linterOption_281_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v_linterOption_281_);
if (v_isSharedCheck_312_ == 0)
{
lean_object* v_unused_313_; 
v_unused_313_ = lean_ctor_get(v_linterOption_281_, 1);
lean_dec(v_unused_313_);
v___x_295_ = v_linterOption_281_;
v_isShared_296_ = v_isSharedCheck_312_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_name_293_);
lean_dec(v_linterOption_281_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_312_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_297_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__1, &l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__1_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__1);
lean_inc(v_name_293_);
v___x_298_ = l_Lean_MessageData_ofName(v_name_293_);
if (v_isShared_296_ == 0)
{
lean_ctor_set_tag(v___x_295_, 8);
lean_ctor_set(v___x_295_, 1, v___x_298_);
lean_ctor_set(v___x_295_, 0, v___x_297_);
v___x_300_ = v___x_295_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v___x_298_);
v___x_300_ = v_reuseFailAlloc_311_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v_disable_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___y_309_; uint8_t v___y_310_; 
v___x_301_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__3, &l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__3_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___closed__3);
v___x_302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_300_);
lean_ctor_set(v___x_302_, 1, v___x_301_);
v_disable_303_ = l_Lean_MessageData_note(v___x_302_);
v___x_304_ = l_Lean_Linter_linterMessageTag;
v___x_305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_305_, 0, v_msg_283_);
lean_ctor_set(v___x_305_, 1, v_disable_303_);
v___x_306_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_304_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
v___x_307_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_307_, 0, v_name_293_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
lean_inc(v_stx_282_);
v___x_308_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_308_, 0, v_stx_282_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0(v_stx_282_, v___x_308_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_309_ = _res.v0;
v___y_310_ = _res.v1;
}
lean_dec(v_stx_282_);
struct lean_results_1 _res = {v___y_309_, v___y_310_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0___boxed(lean_object* v_linterOption_314_, lean_object* v_stx_315_, lean_object* v_msg_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0(v_linterOption_314_, v_stx_315_, v_msg_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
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
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__1(void){
_start:
{
lean_object* v___x_328_; lean_object* v_msg_329_; 
v___x_328_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__0));
v_msg_329_ = l_Lean_stringToMessageData(v___x_328_);
return v_msg_329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa(lean_object* v_initialState_338_, lean_object* v_ref_339_, lean_object* v_replacement_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v_msg_351_; lean_object* v___y_352_; lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v___y_359_; lean_object* v_msg_363_; lean_object* v___x_364_; lean_object* v___y_365_; uint8_t v___y_366_; 
v_msg_363_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__1, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__1_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__1);
v___x_364_ = lean_box(0);
lean_inc(v_replacement_340_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_isValidTactic(v_initialState_338_, v_replacement_340_, v___x_364_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
uint8_t v___x_367_; 
v___x_367_ = lean_unbox(v___y_365_);
lean_dec(v___y_365_);
if (v___x_367_ == 0)
{
lean_dec(v_replacement_340_);
v_msg_351_ = v_msg_363_;
v___y_352_ = v_a_341_;
v___y_353_ = v_a_342_;
v___y_354_ = v_a_343_;
v___y_355_ = v_a_344_;
v___y_356_ = v_a_345_;
v___y_357_ = v_a_346_;
v___y_358_ = v_a_347_;
v___y_359_ = v_a_348_;
goto v___jp_350_;
}
else
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; lean_object* v___y_379_; uint8_t v___y_380_; 
v___x_368_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__3));
v___x_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_369_, 0, v___x_368_);
lean_ctor_set(v___x_369_, 1, v_replacement_340_);
v___x_370_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v___x_364_);
lean_ctor_set(v___x_370_, 2, v___x_364_);
lean_ctor_set(v___x_370_, 3, v___x_364_);
lean_ctor_set(v___x_370_, 4, v___x_364_);
lean_ctor_set(v___x_370_, 5, v___x_364_);
lean_inc(v_ref_339_);
v___x_371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_371_, 0, v_ref_339_);
v___x_372_ = 4;
lean_inc_ref(v___x_371_);
v___x_373_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_373_, 0, v___x_370_);
lean_ctor_set(v___x_373_, 1, v___x_371_);
lean_ctor_set(v___x_373_, 2, v___x_364_);
lean_ctor_set_uint8(v___x_373_, sizeof(void*)*3, v___x_372_);
v___x_374_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__6));
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_mk_empty_array_with_capacity(v___x_375_);
v___x_377_ = lean_array_push(v___x_376_, v___x_373_);
v___x_378_ = 0;
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_374_, v___x_377_, v___x_371_, v___x_364_, v___x_378_, v_a_347_, v_a_348_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
lean_dec_ref(v___x_377_);
if (v___y_380_ == 0)
{
lean_object* v___x_381_; 
v___x_381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_381_, 0, v_msg_363_);
lean_ctor_set(v___x_381_, 1, v___y_379_);
v_msg_351_ = v___x_381_;
v___y_352_ = v_a_341_;
v___y_353_ = v_a_342_;
v___y_354_ = v_a_343_;
v___y_355_ = v_a_344_;
v___y_356_ = v_a_345_;
v___y_357_ = v_a_346_;
v___y_358_ = v_a_347_;
v___y_359_ = v_a_348_;
goto v___jp_350_;
}
else
{
uint8_t v_tag_382_; 
lean_dec(v_ref_339_);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___y_379_, v_tag_382_};
return _res;
}
}
}
else
{
uint8_t v_tag_383_; 
lean_dec(v_replacement_340_);
lean_dec(v_ref_339_);
v_tag_383_ = 1;
struct lean_results_1 _res = {v___y_365_, v_tag_383_};
return _res;
}
v___jp_350_:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_linter_unnecessarySimpa;
return l_Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0(v___x_360_, v_ref_339_, v_msg_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___boxed(lean_object* v_initialState_384_, lean_object* v_ref_385_, lean_object* v_replacement_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa(v_initialState_384_, v_ref_385_, v_replacement_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_);
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1(lean_object* v_ref_397_, lean_object* v_msgData_398_, uint8_t v_severity_399_, uint8_t v_isSilent_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg(v_ref_397_, v_msgData_398_, v_severity_399_, v_isSilent_400_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_412_, lean_object* v_msgData_413_, lean_object* v_severity_414_, lean_object* v_isSilent_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
uint8_t v_severity_boxed_425_; uint8_t v_isSilent_boxed_426_; lean_object* v_res_427_; 
v_severity_boxed_425_ = lean_unbox(v_severity_414_);
v_isSilent_boxed_426_ = lean_unbox(v_isSilent_415_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1(v_ref_412_, v_msgData_413_, v_severity_boxed_425_, v_isSilent_boxed_426_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v_ref_412_);
return v_res_427_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_box(0);
v___x_429_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
return v___x_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg(){
_start:
{
lean_object* v___x_432_; uint8_t v_tag_433_; 
v___x_432_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___closed__0);
v_tag_433_ = 1;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg___boxed(lean_object* v___y_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0(lean_object* v_00_u03b1_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___boxed(lean_object* v_00_u03b1_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v_res_458_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0(v_00_u03b1_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
v_res_458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_458_, 0, _res.v0);
}
lean_dec(v___y_456_);
lean_dec_ref(v___y_455_);
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
return v_res_458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___lam__0(lean_object* v_x_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
lean_object* v___x_469_; 
lean_inc(v___y_463_);
lean_inc_ref(v___y_462_);
lean_inc(v___y_461_);
lean_inc_ref(v___y_460_);
v___x_469_ = lean_apply_9(v_x_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_469_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_469_);
lean_dec_ref(v___x_469_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___lam__0___boxed(lean_object* v_x_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___lam__0(v_x_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg(lean_object* v_mvarId_481_, lean_object* v_x_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
lean_object* v___f_492_; lean_object* v___y_493_; uint8_t v___y_494_; 
lean_inc(v___y_486_);
lean_inc_ref(v___y_485_);
lean_inc(v___y_484_);
lean_inc_ref(v___y_483_);
v___f_492_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_492_, 0, v_x_482_);
lean_closure_set(v___f_492_, 1, v___y_483_);
lean_closure_set(v___f_492_, 2, v___y_484_);
lean_closure_set(v___f_492_, 3, v___y_485_);
lean_closure_set(v___f_492_, 4, v___y_486_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_481_, v___f_492_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v___y_493_ = _res.v0;
v___y_494_ = _res.v1;
}
if (v___y_494_ == 0)
{
struct lean_results_1 _res = {v___y_493_, v___y_494_};
return _res;
}
else
{
uint8_t v_tag_495_; 
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_493_, v_tag_495_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg___boxed(lean_object* v_mvarId_496_, lean_object* v_x_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
lean_object* v_res_507_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg(v_mvarId_496_, v_x_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
lean_dec(v___y_503_);
lean_dec_ref(v___y_502_);
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3(lean_object* v_00_u03b1_508_, lean_object* v_mvarId_509_, lean_object* v_x_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg(v_mvarId_509_, v_x_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___boxed(lean_object* v_00_u03b1_522_, lean_object* v_mvarId_523_, lean_object* v_x_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_){
_start:
{
lean_object* v_res_534_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3(v_00_u03b1_522_, v_mvarId_523_, v_x_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_);
v_res_534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_534_, 0, _res.v0);
}
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
lean_dec_ref(v___y_529_);
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
return v_res_534_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_535_ = lean_unsigned_to_nat(32u);
v___x_536_ = lean_mk_empty_array_with_capacity(v___x_535_);
v___x_537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_537_, 0, v___x_536_);
return v___x_537_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__1(void){
_start:
{
size_t v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_538_ = ((size_t)5ULL);
v___x_539_ = lean_unsigned_to_nat(0u);
v___x_540_ = lean_unsigned_to_nat(32u);
v___x_541_ = lean_mk_empty_array_with_capacity(v___x_540_);
v___x_542_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__0);
v___x_543_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_543_, 0, v___x_542_);
lean_ctor_set(v___x_543_, 1, v___x_541_);
lean_ctor_set(v___x_543_, 2, v___x_539_);
lean_ctor_set(v___x_543_, 3, v___x_539_);
lean_ctor_set_usize(v___x_543_, 4, v___x_538_);
return v___x_543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg(lean_object* v___y_544_){
_start:
{
lean_object* v___x_546_; lean_object* v_infoState_547_; lean_object* v_trees_548_; lean_object* v___x_549_; lean_object* v_infoState_550_; lean_object* v_env_551_; lean_object* v_nextMacroScope_552_; lean_object* v_ngen_553_; lean_object* v_auxDeclNGen_554_; lean_object* v_traceState_555_; lean_object* v_cache_556_; lean_object* v_recordedDeps_557_; lean_object* v_messages_558_; lean_object* v_snapshotTasks_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_580_; 
v___x_546_ = lean_st_ref_get(v___y_544_);
v_infoState_547_ = lean_ctor_get(v___x_546_, 8);
lean_inc_ref(v_infoState_547_);
lean_dec(v___x_546_);
v_trees_548_ = lean_ctor_get(v_infoState_547_, 2);
lean_inc_ref(v_trees_548_);
lean_dec_ref(v_infoState_547_);
v___x_549_ = lean_st_ref_take(v___y_544_);
v_infoState_550_ = lean_ctor_get(v___x_549_, 8);
v_env_551_ = lean_ctor_get(v___x_549_, 0);
v_nextMacroScope_552_ = lean_ctor_get(v___x_549_, 1);
v_ngen_553_ = lean_ctor_get(v___x_549_, 2);
v_auxDeclNGen_554_ = lean_ctor_get(v___x_549_, 3);
v_traceState_555_ = lean_ctor_get(v___x_549_, 4);
v_cache_556_ = lean_ctor_get(v___x_549_, 5);
v_recordedDeps_557_ = lean_ctor_get(v___x_549_, 6);
v_messages_558_ = lean_ctor_get(v___x_549_, 7);
v_snapshotTasks_559_ = lean_ctor_get(v___x_549_, 9);
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_549_);
if (v_isSharedCheck_580_ == 0)
{
v___x_561_ = v___x_549_;
v_isShared_562_ = v_isSharedCheck_580_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_snapshotTasks_559_);
lean_inc(v_infoState_550_);
lean_inc(v_messages_558_);
lean_inc(v_recordedDeps_557_);
lean_inc(v_cache_556_);
lean_inc(v_traceState_555_);
lean_inc(v_auxDeclNGen_554_);
lean_inc(v_ngen_553_);
lean_inc(v_nextMacroScope_552_);
lean_inc(v_env_551_);
lean_dec(v___x_549_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_580_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
uint8_t v_enabled_563_; lean_object* v_assignment_564_; lean_object* v_lazyAssignment_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_578_; 
v_enabled_563_ = lean_ctor_get_uint8(v_infoState_550_, sizeof(void*)*3);
v_assignment_564_ = lean_ctor_get(v_infoState_550_, 0);
v_lazyAssignment_565_ = lean_ctor_get(v_infoState_550_, 1);
v_isSharedCheck_578_ = !lean_is_exclusive(v_infoState_550_);
if (v_isSharedCheck_578_ == 0)
{
lean_object* v_unused_579_; 
v_unused_579_ = lean_ctor_get(v_infoState_550_, 2);
lean_dec(v_unused_579_);
v___x_567_ = v_infoState_550_;
v_isShared_568_ = v_isSharedCheck_578_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_lazyAssignment_565_);
lean_inc(v_assignment_564_);
lean_dec(v_infoState_550_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_578_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v___x_571_; 
v___x_569_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___closed__1);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 2, v___x_569_);
v___x_571_ = v___x_567_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_assignment_564_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_lazyAssignment_565_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v___x_569_);
lean_ctor_set_uint8(v_reuseFailAlloc_577_, sizeof(void*)*3, v_enabled_563_);
v___x_571_ = v_reuseFailAlloc_577_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_573_; 
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 8, v___x_571_);
v___x_573_ = v___x_561_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_env_551_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_nextMacroScope_552_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_ngen_553_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_auxDeclNGen_554_);
lean_ctor_set(v_reuseFailAlloc_576_, 4, v_traceState_555_);
lean_ctor_set(v_reuseFailAlloc_576_, 5, v_cache_556_);
lean_ctor_set(v_reuseFailAlloc_576_, 6, v_recordedDeps_557_);
lean_ctor_set(v_reuseFailAlloc_576_, 7, v_messages_558_);
lean_ctor_set(v_reuseFailAlloc_576_, 8, v___x_571_);
lean_ctor_set(v_reuseFailAlloc_576_, 9, v_snapshotTasks_559_);
v___x_573_ = v_reuseFailAlloc_576_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_574_; uint8_t v_tag_575_; 
v___x_574_ = lean_st_ref_put(v___y_544_, v___x_573_);
v_tag_575_ = 0;
struct lean_results_1 _res = {v_trees_548_, v_tag_575_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg___boxed(lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg(v___y_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v___y_581_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6(lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg(v___y_591_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___boxed(lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6(v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v_res_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_604_, 0, _res.v0);
}
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec(v___y_598_);
lean_dec_ref(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
return v_res_604_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(lean_object* v_msg_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v___f_616_; lean_object* v___x_77180__overap_617_; lean_object* v___x_618_; 
v___f_616_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8___closed__0));
v___x_77180__overap_617_ = lean_panic_fn_borrowed(v___f_616_, v_msg_606_);
lean_inc(v___y_614_);
lean_inc_ref(v___y_613_);
lean_inc(v___y_612_);
lean_inc_ref(v___y_611_);
lean_inc(v___y_610_);
lean_inc_ref(v___y_609_);
lean_inc(v___y_608_);
lean_inc_ref(v___y_607_);
v___x_618_ = lean_apply_9(v___x_77180__overap_617_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_618_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_618_);
lean_dec_ref(v___x_618_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8___boxed(lean_object* v_msg_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v_res_629_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v_msg_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_);
v_res_629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_629_, 0, _res.v0);
}
lean_dec(v___y_627_);
lean_dec_ref(v___y_626_);
lean_dec(v___y_625_);
lean_dec_ref(v___y_624_);
lean_dec(v___y_623_);
lean_dec_ref(v___y_622_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
return v_res_629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__0(lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
lean_object* v_ref_639_; uint8_t v___x_640_; lean_object* v___x_641_; uint8_t v_tag_642_; 
v_ref_639_ = lean_ctor_get(v___y_636_, 2);
v___x_640_ = 0;
v___x_641_ = l_Lean_SourceInfo_fromRef(v_ref_639_, v___x_640_);
v_tag_642_ = 0;
struct lean_results_1 _res = {v___x_641_, v_tag_642_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__0___boxed(lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__0(v___y_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
return v_res_652_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3(void){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l_Array_mkArray0___redArg();
return v___x_657_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1(lean_object* v_squeeze_669_, lean_object* v_unfold_670_, lean_object* v___x_671_, lean_object* v___x_672_, lean_object* v___x_673_, lean_object* v___x_674_, lean_object* v___x_675_, lean_object* v_args_676_, lean_object* v_only_677_, uint8_t v___x_678_, lean_object* v___y_679_, lean_object* v_loc_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
if (!lean_is_scalar(v_squeeze_669_))
{
if (!lean_is_scalar(v_unfold_670_))
{
lean_object* v_ref_860_; uint8_t v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_908_; 
v_ref_860_ = lean_ctor_get(v___y_687_, 2);
v___x_861_ = 0;
v___x_862_ = l_Lean_SourceInfo_fromRef(v_ref_860_, v___x_861_);
v___x_863_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__13));
lean_inc_ref_n(v___x_673_, 2);
lean_inc_ref_n(v___x_672_, 2);
lean_inc_ref_n(v___x_671_, 2);
v___x_864_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_863_);
v___x_865_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__14));
lean_inc(v___x_862_);
v___x_866_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_862_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v___x_867_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__11));
v___x_868_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_867_);
v___x_869_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2));
v___x_870_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3);
if (!lean_is_scalar(v___y_679_))
{
lean_object* v_val_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v_val_918_ = lean_ctor_get(v___y_679_, 0);
lean_inc(v_val_918_);
lean_dec_ref_known(v___y_679_, 1);
v___x_919_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___x_920_ = lean_array_push(v___x_919_, v_val_918_);
v___y_908_ = v___x_920_;
goto v___jp_907_;
}
else
{
lean_object* v___x_917_; 
v___x_917_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_908_ = v___x_917_;
goto v___jp_907_;
}
v___jp_871_:
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; uint8_t v_tag_880_; 
v___x_876_ = l_Array_append___redArg(v___x_870_, v___y_875_);
lean_dec_ref(v___y_875_);
lean_inc_n(v___x_862_, 2);
v___x_877_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_877_, 0, v___x_862_);
lean_ctor_set(v___x_877_, 1, v___x_869_);
lean_ctor_set(v___x_877_, 2, v___x_876_);
v___x_878_ = l_Lean_Syntax_node5(v___x_862_, v___x_868_, v___x_674_, v___y_872_, v___y_874_, v___y_873_, v___x_877_);
v___x_879_ = l_Lean_Syntax_node2(v___x_862_, v___x_864_, v___x_866_, v___x_878_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v___x_879_, v_tag_880_};
return _res;
}
v___jp_881_:
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = l_Array_append___redArg(v___x_870_, v___y_884_);
lean_dec_ref(v___y_884_);
lean_inc(v___x_862_);
v___x_886_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_886_, 0, v___x_862_);
lean_ctor_set(v___x_886_, 1, v___x_869_);
lean_ctor_set(v___x_886_, 2, v___x_885_);
if (lean_obj_tag(v_loc_680_) == 1)
{
lean_object* v_val_887_; lean_object* v___x_888_; 
v_val_887_ = lean_ctor_get(v_loc_680_, 0);
lean_inc(v_val_887_);
lean_dec_ref_known(v_loc_680_, 1);
v___x_888_ = l_Array_mkArray1___redArg(v_val_887_);
v___y_872_ = v___y_882_;
v___y_873_ = v___x_886_;
v___y_874_ = v___y_883_;
v___y_875_ = v___x_888_;
goto v___jp_871_;
}
else
{
lean_object* v___x_889_; 
lean_dec(v_loc_680_);
v___x_889_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_872_ = v___y_882_;
v___y_873_ = v___x_886_;
v___y_874_ = v___y_883_;
v___y_875_ = v___x_889_;
goto v___jp_871_;
}
}
v___jp_890_:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = l_Array_append___redArg(v___x_870_, v___y_892_);
lean_dec_ref(v___y_892_);
lean_inc(v___x_862_);
v___x_894_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_894_, 0, v___x_862_);
lean_ctor_set(v___x_894_, 1, v___x_869_);
lean_ctor_set(v___x_894_, 2, v___x_893_);
if (lean_obj_tag(v_args_676_) == 1)
{
lean_object* v_val_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v_val_895_ = lean_ctor_get(v_args_676_, 0);
v___x_896_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12));
v___x_897_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_896_);
v___x_898_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___x_862_, 4);
v___x_899_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_862_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v___x_900_ = l_Array_append___redArg(v___x_870_, v_val_895_);
v___x_901_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_901_, 0, v___x_862_);
lean_ctor_set(v___x_901_, 1, v___x_869_);
lean_ctor_set(v___x_901_, 2, v___x_900_);
v___x_902_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_903_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_862_);
lean_ctor_set(v___x_903_, 1, v___x_902_);
v___x_904_ = l_Lean_Syntax_node3(v___x_862_, v___x_897_, v___x_899_, v___x_901_, v___x_903_);
v___x_905_ = l_Array_mkArray1___redArg(v___x_904_);
v___y_882_ = v___y_891_;
v___y_883_ = v___x_894_;
v___y_884_ = v___x_905_;
goto v___jp_881_;
}
else
{
lean_object* v___x_906_; 
lean_dec_ref(v___x_673_);
lean_dec_ref(v___x_672_);
lean_dec_ref(v___x_671_);
v___x_906_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_882_ = v___y_891_;
v___y_883_ = v___x_894_;
v___y_884_ = v___x_906_;
goto v___jp_881_;
}
}
v___jp_907_:
{
lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_909_ = l_Array_append___redArg(v___x_870_, v___y_908_);
lean_dec_ref(v___y_908_);
lean_inc(v___x_862_);
v___x_910_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_910_, 0, v___x_862_);
lean_ctor_set(v___x_910_, 1, v___x_869_);
lean_ctor_set(v___x_910_, 2, v___x_909_);
if (lean_obj_tag(v_only_677_) == 1)
{
lean_object* v_val_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v_val_911_ = lean_ctor_get(v_only_677_, 0);
v___x_912_ = l_Lean_SourceInfo_fromRef(v_val_911_, v___x_678_);
v___x_913_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_914_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_912_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = l_Array_mkArray1___redArg(v___x_914_);
v___y_891_ = v___x_910_;
v___y_892_ = v___x_915_;
goto v___jp_890_;
}
else
{
lean_object* v___x_916_; 
v___x_916_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_891_ = v___x_910_;
v___y_892_ = v___x_916_;
goto v___jp_890_;
}
}
}
else
{
lean_object* v_ref_798_; uint8_t v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_847_; 
v_ref_798_ = lean_ctor_get(v___y_687_, 2);
v___x_799_ = 0;
v___x_800_ = l_Lean_SourceInfo_fromRef(v_ref_798_, v___x_799_);
v___x_801_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__9));
lean_inc_ref_n(v___x_673_, 2);
lean_inc_ref_n(v___x_672_, 2);
lean_inc_ref_n(v___x_671_, 2);
v___x_802_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_801_);
v___x_803_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__10));
lean_inc_n(v___x_800_, 2);
v___x_804_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_800_);
lean_ctor_set(v___x_804_, 1, v___x_803_);
v___x_805_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2));
v___x_806_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3);
v___x_807_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_807_, 0, v___x_800_);
lean_ctor_set(v___x_807_, 1, v___x_805_);
lean_ctor_set(v___x_807_, 2, v___x_806_);
v___x_808_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__11));
v___x_809_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_808_);
if (!lean_is_scalar(v___y_679_))
{
lean_object* v_val_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v_val_857_ = lean_ctor_get(v___y_679_, 0);
lean_inc(v_val_857_);
lean_dec_ref_known(v___y_679_, 1);
v___x_858_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___x_859_ = lean_array_push(v___x_858_, v_val_857_);
v___y_847_ = v___x_859_;
goto v___jp_846_;
}
else
{
lean_object* v___x_856_; 
v___x_856_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_847_ = v___x_856_;
goto v___jp_846_;
}
v___jp_810_:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v_tag_819_; 
v___x_815_ = l_Array_append___redArg(v___x_806_, v___y_814_);
lean_dec_ref(v___y_814_);
lean_inc_n(v___x_800_, 2);
v___x_816_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_816_, 0, v___x_800_);
lean_ctor_set(v___x_816_, 1, v___x_805_);
lean_ctor_set(v___x_816_, 2, v___x_815_);
v___x_817_ = l_Lean_Syntax_node5(v___x_800_, v___x_809_, v___x_674_, v___y_811_, v___y_812_, v___y_813_, v___x_816_);
v___x_818_ = l_Lean_Syntax_node3(v___x_800_, v___x_802_, v___x_804_, v___x_807_, v___x_817_);
v_tag_819_ = 0;
struct lean_results_1 _res = {v___x_818_, v_tag_819_};
return _res;
}
v___jp_820_:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = l_Array_append___redArg(v___x_806_, v___y_823_);
lean_dec_ref(v___y_823_);
lean_inc(v___x_800_);
v___x_825_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_825_, 0, v___x_800_);
lean_ctor_set(v___x_825_, 1, v___x_805_);
lean_ctor_set(v___x_825_, 2, v___x_824_);
if (lean_obj_tag(v_loc_680_) == 1)
{
lean_object* v_val_826_; lean_object* v___x_827_; 
v_val_826_ = lean_ctor_get(v_loc_680_, 0);
lean_inc(v_val_826_);
lean_dec_ref_known(v_loc_680_, 1);
v___x_827_ = l_Array_mkArray1___redArg(v_val_826_);
v___y_811_ = v___y_821_;
v___y_812_ = v___y_822_;
v___y_813_ = v___x_825_;
v___y_814_ = v___x_827_;
goto v___jp_810_;
}
else
{
lean_object* v___x_828_; 
lean_dec(v_loc_680_);
v___x_828_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_811_ = v___y_821_;
v___y_812_ = v___y_822_;
v___y_813_ = v___x_825_;
v___y_814_ = v___x_828_;
goto v___jp_810_;
}
}
v___jp_829_:
{
lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_832_ = l_Array_append___redArg(v___x_806_, v___y_831_);
lean_dec_ref(v___y_831_);
lean_inc(v___x_800_);
v___x_833_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_833_, 0, v___x_800_);
lean_ctor_set(v___x_833_, 1, v___x_805_);
lean_ctor_set(v___x_833_, 2, v___x_832_);
if (lean_obj_tag(v_args_676_) == 1)
{
lean_object* v_val_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v_val_834_ = lean_ctor_get(v_args_676_, 0);
v___x_835_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12));
v___x_836_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_835_);
v___x_837_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___x_800_, 4);
v___x_838_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_800_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = l_Array_append___redArg(v___x_806_, v_val_834_);
v___x_840_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_840_, 0, v___x_800_);
lean_ctor_set(v___x_840_, 1, v___x_805_);
lean_ctor_set(v___x_840_, 2, v___x_839_);
v___x_841_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_842_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_800_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v___x_843_ = l_Lean_Syntax_node3(v___x_800_, v___x_836_, v___x_838_, v___x_840_, v___x_842_);
v___x_844_ = l_Array_mkArray1___redArg(v___x_843_);
v___y_821_ = v___y_830_;
v___y_822_ = v___x_833_;
v___y_823_ = v___x_844_;
goto v___jp_820_;
}
else
{
lean_object* v___x_845_; 
lean_dec_ref(v___x_673_);
lean_dec_ref(v___x_672_);
lean_dec_ref(v___x_671_);
v___x_845_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_821_ = v___y_830_;
v___y_822_ = v___x_833_;
v___y_823_ = v___x_845_;
goto v___jp_820_;
}
}
v___jp_846_:
{
lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_848_ = l_Array_append___redArg(v___x_806_, v___y_847_);
lean_dec_ref(v___y_847_);
lean_inc(v___x_800_);
v___x_849_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_849_, 0, v___x_800_);
lean_ctor_set(v___x_849_, 1, v___x_805_);
lean_ctor_set(v___x_849_, 2, v___x_848_);
if (lean_obj_tag(v_only_677_) == 1)
{
lean_object* v_val_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v_val_850_ = lean_ctor_get(v_only_677_, 0);
v___x_851_ = l_Lean_SourceInfo_fromRef(v_val_850_, v___x_678_);
v___x_852_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_853_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_853_, 0, v___x_851_);
lean_ctor_set(v___x_853_, 1, v___x_852_);
v___x_854_ = l_Array_mkArray1___redArg(v___x_853_);
v___y_830_ = v___x_849_;
v___y_831_ = v___x_854_;
goto v___jp_829_;
}
else
{
lean_object* v___x_855_; 
v___x_855_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_830_ = v___x_849_;
v___y_831_ = v___x_855_;
goto v___jp_829_;
}
}
}
}
else
{
uint8_t v___x_690_; 
v___x_690_ = 0;
if (!lean_is_scalar(v_unfold_670_))
{
lean_object* v_ref_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___y_753_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_785_; 
v_ref_744_ = lean_ctor_get(v___y_687_, 2);
v___x_745_ = l_Lean_SourceInfo_fromRef(v_ref_744_, v___x_690_);
v___x_746_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__7));
v___x_747_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_746_);
v___x_748_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__8));
lean_inc(v___x_745_);
v___x_749_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_749_, 0, v___x_745_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
v___x_750_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2));
v___x_751_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3);
if (!lean_is_scalar(v___y_679_))
{
lean_object* v_val_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v_val_795_ = lean_ctor_get(v___y_679_, 0);
lean_inc(v_val_795_);
lean_dec_ref_known(v___y_679_, 1);
v___x_796_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___x_797_ = lean_array_push(v___x_796_, v_val_795_);
v___y_785_ = v___x_797_;
goto v___jp_784_;
}
else
{
lean_object* v___x_794_; 
v___x_794_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_785_ = v___x_794_;
goto v___jp_784_;
}
v___jp_752_:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v_tag_760_; 
v___x_757_ = l_Array_append___redArg(v___x_751_, v___y_756_);
lean_dec_ref(v___y_756_);
lean_inc(v___x_745_);
v___x_758_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_758_, 0, v___x_745_);
lean_ctor_set(v___x_758_, 1, v___x_750_);
lean_ctor_set(v___x_758_, 2, v___x_757_);
v___x_759_ = l_Lean_Syntax_node6(v___x_745_, v___x_747_, v___x_749_, v___x_674_, v___y_755_, v___y_753_, v___y_754_, v___x_758_);
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
v___jp_761_:
{
lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_765_ = l_Array_append___redArg(v___x_751_, v___y_764_);
lean_dec_ref(v___y_764_);
lean_inc(v___x_745_);
v___x_766_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_766_, 0, v___x_745_);
lean_ctor_set(v___x_766_, 1, v___x_750_);
lean_ctor_set(v___x_766_, 2, v___x_765_);
if (lean_obj_tag(v_loc_680_) == 1)
{
lean_object* v_val_767_; lean_object* v___x_768_; 
v_val_767_ = lean_ctor_get(v_loc_680_, 0);
lean_inc(v_val_767_);
lean_dec_ref_known(v_loc_680_, 1);
v___x_768_ = l_Array_mkArray1___redArg(v_val_767_);
v___y_753_ = v___y_762_;
v___y_754_ = v___x_766_;
v___y_755_ = v___y_763_;
v___y_756_ = v___x_768_;
goto v___jp_752_;
}
else
{
lean_object* v___x_769_; 
lean_dec(v_loc_680_);
v___x_769_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_753_ = v___y_762_;
v___y_754_ = v___x_766_;
v___y_755_ = v___y_763_;
v___y_756_ = v___x_769_;
goto v___jp_752_;
}
}
v___jp_770_:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = l_Array_append___redArg(v___x_751_, v___y_772_);
lean_dec_ref(v___y_772_);
lean_inc(v___x_745_);
v___x_774_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_774_, 0, v___x_745_);
lean_ctor_set(v___x_774_, 1, v___x_750_);
lean_ctor_set(v___x_774_, 2, v___x_773_);
if (lean_obj_tag(v_args_676_) == 1)
{
lean_object* v_val_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v_val_775_ = lean_ctor_get(v_args_676_, 0);
v___x_776_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___x_745_, 3);
v___x_777_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_745_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = l_Array_append___redArg(v___x_751_, v_val_775_);
v___x_779_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_779_, 0, v___x_745_);
lean_ctor_set(v___x_779_, 1, v___x_750_);
lean_ctor_set(v___x_779_, 2, v___x_778_);
v___x_780_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_781_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_745_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
v___x_782_ = l_Array_mkArray3___redArg(v___x_777_, v___x_779_, v___x_781_);
v___y_762_ = v___x_774_;
v___y_763_ = v___y_771_;
v___y_764_ = v___x_782_;
goto v___jp_761_;
}
else
{
lean_object* v___x_783_; 
v___x_783_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_762_ = v___x_774_;
v___y_763_ = v___y_771_;
v___y_764_ = v___x_783_;
goto v___jp_761_;
}
}
v___jp_784_:
{
lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_786_ = l_Array_append___redArg(v___x_751_, v___y_785_);
lean_dec_ref(v___y_785_);
lean_inc(v___x_745_);
v___x_787_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_787_, 0, v___x_745_);
lean_ctor_set(v___x_787_, 1, v___x_750_);
lean_ctor_set(v___x_787_, 2, v___x_786_);
if (lean_obj_tag(v_only_677_) == 1)
{
lean_object* v_val_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v_val_788_ = lean_ctor_get(v_only_677_, 0);
v___x_789_ = l_Lean_SourceInfo_fromRef(v_val_788_, v___x_678_);
v___x_790_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_791_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_791_, 0, v___x_789_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = l_Array_mkArray1___redArg(v___x_791_);
v___y_771_ = v___x_787_;
v___y_772_ = v___x_792_;
goto v___jp_770_;
}
else
{
lean_object* v___x_793_; 
v___x_793_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_771_ = v___x_787_;
v___y_772_ = v___x_793_;
goto v___jp_770_;
}
}
}
else
{
lean_object* v_ref_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_717_; lean_object* v___y_718_; lean_object* v___y_731_; 
v_ref_691_ = lean_ctor_get(v___y_687_, 2);
v___x_692_ = l_Lean_SourceInfo_fromRef(v_ref_691_, v___x_690_);
v___x_693_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__0));
v___x_694_ = l_Lean_Name_mkStr4(v___x_671_, v___x_672_, v___x_673_, v___x_693_);
lean_inc(v___x_692_);
v___x_695_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_695_, 0, v___x_692_);
lean_ctor_set(v___x_695_, 1, v___x_693_);
v___x_696_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2));
v___x_697_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3);
if (!lean_is_scalar(v___y_679_))
{
lean_object* v_val_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_val_741_ = lean_ctor_get(v___y_679_, 0);
lean_inc(v_val_741_);
lean_dec_ref_known(v___y_679_, 1);
v___x_742_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___x_743_ = lean_array_push(v___x_742_, v_val_741_);
v___y_731_ = v___x_743_;
goto v___jp_730_;
}
else
{
lean_object* v___x_740_; 
v___x_740_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_731_ = v___x_740_;
goto v___jp_730_;
}
v___jp_698_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; uint8_t v_tag_706_; 
v___x_703_ = l_Array_append___redArg(v___x_697_, v___y_702_);
lean_dec_ref(v___y_702_);
lean_inc(v___x_692_);
v___x_704_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_704_, 0, v___x_692_);
lean_ctor_set(v___x_704_, 1, v___x_696_);
lean_ctor_set(v___x_704_, 2, v___x_703_);
v___x_705_ = l_Lean_Syntax_node6(v___x_692_, v___x_694_, v___x_695_, v___x_674_, v___y_699_, v___y_701_, v___y_700_, v___x_704_);
v_tag_706_ = 0;
struct lean_results_1 _res = {v___x_705_, v_tag_706_};
return _res;
}
v___jp_707_:
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = l_Array_append___redArg(v___x_697_, v___y_710_);
lean_dec_ref(v___y_710_);
lean_inc(v___x_692_);
v___x_712_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_712_, 0, v___x_692_);
lean_ctor_set(v___x_712_, 1, v___x_696_);
lean_ctor_set(v___x_712_, 2, v___x_711_);
if (lean_obj_tag(v_loc_680_) == 1)
{
lean_object* v_val_713_; lean_object* v___x_714_; 
v_val_713_ = lean_ctor_get(v_loc_680_, 0);
lean_inc(v_val_713_);
lean_dec_ref_known(v_loc_680_, 1);
v___x_714_ = l_Array_mkArray1___redArg(v_val_713_);
v___y_699_ = v___y_708_;
v___y_700_ = v___x_712_;
v___y_701_ = v___y_709_;
v___y_702_ = v___x_714_;
goto v___jp_698_;
}
else
{
lean_object* v___x_715_; 
lean_dec(v_loc_680_);
v___x_715_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_699_ = v___y_708_;
v___y_700_ = v___x_712_;
v___y_701_ = v___y_709_;
v___y_702_ = v___x_715_;
goto v___jp_698_;
}
}
v___jp_716_:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = l_Array_append___redArg(v___x_697_, v___y_718_);
lean_dec_ref(v___y_718_);
lean_inc(v___x_692_);
v___x_720_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_720_, 0, v___x_692_);
lean_ctor_set(v___x_720_, 1, v___x_696_);
lean_ctor_set(v___x_720_, 2, v___x_719_);
if (lean_obj_tag(v_args_676_) == 1)
{
lean_object* v_val_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v_val_721_ = lean_ctor_get(v_args_676_, 0);
v___x_722_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___x_692_, 3);
v___x_723_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_692_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
v___x_724_ = l_Array_append___redArg(v___x_697_, v_val_721_);
v___x_725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_725_, 0, v___x_692_);
lean_ctor_set(v___x_725_, 1, v___x_696_);
lean_ctor_set(v___x_725_, 2, v___x_724_);
v___x_726_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_727_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_727_, 0, v___x_692_);
lean_ctor_set(v___x_727_, 1, v___x_726_);
v___x_728_ = l_Array_mkArray3___redArg(v___x_723_, v___x_725_, v___x_727_);
v___y_708_ = v___y_717_;
v___y_709_ = v___x_720_;
v___y_710_ = v___x_728_;
goto v___jp_707_;
}
else
{
lean_object* v___x_729_; 
v___x_729_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_708_ = v___y_717_;
v___y_709_ = v___x_720_;
v___y_710_ = v___x_729_;
goto v___jp_707_;
}
}
v___jp_730_:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = l_Array_append___redArg(v___x_697_, v___y_731_);
lean_dec_ref(v___y_731_);
lean_inc(v___x_692_);
v___x_733_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_733_, 0, v___x_692_);
lean_ctor_set(v___x_733_, 1, v___x_696_);
lean_ctor_set(v___x_733_, 2, v___x_732_);
if (lean_obj_tag(v_only_677_) == 1)
{
lean_object* v_val_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; 
v_val_734_ = lean_ctor_get(v_only_677_, 0);
v___x_735_ = l_Lean_SourceInfo_fromRef(v_val_734_, v___x_678_);
v___x_736_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_737_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_735_);
lean_ctor_set(v___x_737_, 1, v___x_736_);
v___x_738_ = l_Array_mkArray1___redArg(v___x_737_);
v___y_717_ = v___x_733_;
v___y_718_ = v___x_738_;
goto v___jp_716_;
}
else
{
lean_object* v___x_739_; 
v___x_739_ = lean_mk_empty_array_with_capacity(v___x_675_);
v___y_717_ = v___x_733_;
v___y_718_ = v___x_739_;
goto v___jp_716_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___boxed(lean_object** _args){
lean_object* v_squeeze_921_ = _args[0];
lean_object* v_unfold_922_ = _args[1];
lean_object* v___x_923_ = _args[2];
lean_object* v___x_924_ = _args[3];
lean_object* v___x_925_ = _args[4];
lean_object* v___x_926_ = _args[5];
lean_object* v___x_927_ = _args[6];
lean_object* v_args_928_ = _args[7];
lean_object* v_only_929_ = _args[8];
lean_object* v___x_930_ = _args[9];
lean_object* v___y_931_ = _args[10];
lean_object* v_loc_932_ = _args[11];
lean_object* v___y_933_ = _args[12];
lean_object* v___y_934_ = _args[13];
lean_object* v___y_935_ = _args[14];
lean_object* v___y_936_ = _args[15];
lean_object* v___y_937_ = _args[16];
lean_object* v___y_938_ = _args[17];
lean_object* v___y_939_ = _args[18];
lean_object* v___y_940_ = _args[19];
lean_object* v___y_941_ = _args[20];
_start:
{
uint8_t v___x_83825__boxed_942_; lean_object* v_res_943_; 
v___x_83825__boxed_942_ = lean_unbox(v___x_930_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1(v_squeeze_921_, v_unfold_922_, v___x_923_, v___x_924_, v___x_925_, v___x_926_, v___x_927_, v_args_928_, v_only_929_, v___x_83825__boxed_942_, v___y_931_, v_loc_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
lean_dec(v___y_940_);
lean_dec_ref(v___y_939_);
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v_only_929_);
lean_dec(v_args_928_);
lean_dec(v___x_927_);
lean_dec(v_unfold_922_);
lean_dec(v_squeeze_921_);
return v_res_943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__2(lean_object* v_a_944_, lean_object* v_trees_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
lean_object* v___x_955_; 
lean_inc(v___y_953_);
lean_inc_ref(v___y_952_);
lean_inc(v___y_951_);
lean_inc_ref(v___y_950_);
lean_inc(v___y_949_);
lean_inc_ref(v___y_948_);
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
v___x_955_ = lean_apply_9(v_a_944_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, lean_box(0));
if (lean_ptr_tag(v___x_955_) == 0)
{
lean_object* v_a_956_; lean_object* v___x_957_; uint8_t v_tag_958_; 
v_a_956_ = lean_ctor_get(v___x_955_, 0);
lean_inc(v_a_956_);
lean_dec_ref_known(v___x_955_, 1);
v___x_957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_957_, 0, v_a_956_);
lean_ctor_set(v___x_957_, 1, v_trees_945_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
else
{
lean_object* v_a_959_; uint8_t v_tag_960_; 
lean_dec_ref(v_trees_945_);
v_a_959_ = lean_ctor_get(v___x_955_, 0);
lean_inc(v_a_959_);
lean_dec_ref_known(v___x_955_, 1);
v_tag_960_ = 1;
struct lean_results_1 _res = {v_a_959_, v_tag_960_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__2___boxed(lean_object* v_a_961_, lean_object* v_trees_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__2(v_a_961_, v_trees_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
v_res_972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_972_, 0, _res.v0);
}
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
return v_res_972_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__1(void){
_start:
{
lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_974_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__0));
v___x_975_ = l_Lean_stringToMessageData(v___x_974_);
return v___x_975_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__3(void){
_start:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__2));
v___x_978_ = l_Lean_stringToMessageData(v___x_977_);
return v___x_978_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3(lean_object* v_a_979_, lean_object* v_a_980_, uint8_t v___x_981_, lean_object* v_a_982_, lean_object* v_mvarCounter_983_, lean_object* v___x_984_, uint8_t v___x_985_, lean_object* v___x_986_, uint8_t v_useReducible_987_, uint8_t v___x_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
lean_object* v___y_998_; uint8_t v___y_999_; 
lean_inc(v_a_979_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_979_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
if (v___y_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___y_1002_; uint8_t v___y_1003_; 
v___x_1000_ = l_Lean_mkIdent(v_a_980_);
lean_inc(v___y_998_);
v___x_1001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1001_, 0, v___y_998_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v___x_1000_, v___x_1001_, v___x_981_, v___x_981_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
if (v___y_1003_ == 0)
{
lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1026_; uint8_t v___y_1027_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(v___x_985_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
v___y_1026_ = _res.v0;
v___y_1027_ = _res.v1;
}
if (v___y_1027_ == 0)
{
lean_object* v___x_1028_; 
lean_dec(v___y_1026_);
lean_inc(v___y_1002_);
v___x_1028_ = lean_infer_type(v___y_1002_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
if (lean_ptr_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1193_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1031_ = v___x_1028_;
v_isShared_1032_ = v_isSharedCheck_1193_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1028_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1193_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
uint8_t v_____do__lift_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1054_; 
if (v_useReducible_987_ == 0)
{
lean_object* v___x_1059_; uint8_t v_foApprox_1060_; uint8_t v_ctxApprox_1061_; uint8_t v_quasiPatternApprox_1062_; uint8_t v_constApprox_1063_; uint8_t v_isDefEqStuckEx_1064_; uint8_t v_unificationHints_1065_; uint8_t v_proofIrrelevance_1066_; uint8_t v_offsetCnstrs_1067_; uint8_t v_transparency_1068_; uint8_t v_etaStruct_1069_; uint8_t v_univApprox_1070_; uint8_t v_iota_1071_; uint8_t v_beta_1072_; uint8_t v_proj_1073_; uint8_t v_zeta_1074_; uint8_t v_zetaDelta_1075_; uint8_t v_zetaUnused_1076_; uint8_t v_zetaHave_1077_; uint8_t v_canUnfoldPredicateConfig_1078_; uint8_t v_stringLitToCtor_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1103_; 
v___x_1059_ = l_Lean_Meta_Context_config(v___y_993_);
v_foApprox_1060_ = lean_ctor_get_uint8(v___x_1059_, 0);
v_ctxApprox_1061_ = lean_ctor_get_uint8(v___x_1059_, 1);
v_quasiPatternApprox_1062_ = lean_ctor_get_uint8(v___x_1059_, 2);
v_constApprox_1063_ = lean_ctor_get_uint8(v___x_1059_, 3);
v_isDefEqStuckEx_1064_ = lean_ctor_get_uint8(v___x_1059_, 4);
v_unificationHints_1065_ = lean_ctor_get_uint8(v___x_1059_, 5);
v_proofIrrelevance_1066_ = lean_ctor_get_uint8(v___x_1059_, 6);
v_offsetCnstrs_1067_ = lean_ctor_get_uint8(v___x_1059_, 8);
v_transparency_1068_ = lean_ctor_get_uint8(v___x_1059_, 9);
v_etaStruct_1069_ = lean_ctor_get_uint8(v___x_1059_, 10);
v_univApprox_1070_ = lean_ctor_get_uint8(v___x_1059_, 11);
v_iota_1071_ = lean_ctor_get_uint8(v___x_1059_, 12);
v_beta_1072_ = lean_ctor_get_uint8(v___x_1059_, 13);
v_proj_1073_ = lean_ctor_get_uint8(v___x_1059_, 14);
v_zeta_1074_ = lean_ctor_get_uint8(v___x_1059_, 15);
v_zetaDelta_1075_ = lean_ctor_get_uint8(v___x_1059_, 16);
v_zetaUnused_1076_ = lean_ctor_get_uint8(v___x_1059_, 17);
v_zetaHave_1077_ = lean_ctor_get_uint8(v___x_1059_, 18);
v_canUnfoldPredicateConfig_1078_ = lean_ctor_get_uint8(v___x_1059_, 19);
v_stringLitToCtor_1079_ = lean_ctor_get_uint8(v___x_1059_, 20);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1059_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1081_ = v___x_1059_;
v_isShared_1082_ = v_isSharedCheck_1103_;
goto v_resetjp_1080_;
}
else
{
lean_dec(v___x_1059_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1103_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
uint8_t v_trackZetaDelta_1083_; lean_object* v_zetaDeltaSet_1084_; lean_object* v_lctx_1085_; lean_object* v_localInstances_1086_; lean_object* v_defEqCtx_x3f_1087_; lean_object* v_synthPendingDepth_1088_; lean_object* v_customCanUnfoldPredicate_x3f_1089_; uint8_t v_univApprox_1090_; uint8_t v_inTypeClassResolution_1091_; uint8_t v_cacheInferType_1092_; lean_object* v___x_1094_; 
v_trackZetaDelta_1083_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7);
v_zetaDeltaSet_1084_ = lean_ctor_get(v___y_993_, 1);
v_lctx_1085_ = lean_ctor_get(v___y_993_, 2);
v_localInstances_1086_ = lean_ctor_get(v___y_993_, 3);
v_defEqCtx_x3f_1087_ = lean_ctor_get(v___y_993_, 4);
v_synthPendingDepth_1088_ = lean_ctor_get(v___y_993_, 5);
v_customCanUnfoldPredicate_x3f_1089_ = lean_ctor_get(v___y_993_, 6);
v_univApprox_1090_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1091_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 2);
v_cacheInferType_1092_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 3);
if (v_isShared_1082_ == 0)
{
v___x_1094_ = v___x_1081_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 0, v_foApprox_1060_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 1, v_ctxApprox_1061_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 2, v_quasiPatternApprox_1062_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 3, v_constApprox_1063_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 4, v_isDefEqStuckEx_1064_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 5, v_unificationHints_1065_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 6, v_proofIrrelevance_1066_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 8, v_offsetCnstrs_1067_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 9, v_transparency_1068_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 10, v_etaStruct_1069_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 11, v_univApprox_1070_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 12, v_iota_1071_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 13, v_beta_1072_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 14, v_proj_1073_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 15, v_zeta_1074_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 16, v_zetaDelta_1075_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 17, v_zetaUnused_1076_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 18, v_zetaHave_1077_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 19, v_canUnfoldPredicateConfig_1078_);
lean_ctor_set_uint8(v_reuseFailAlloc_1102_, 20, v_stringLitToCtor_1079_);
v___x_1094_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
uint64_t v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; 
lean_ctor_set_uint8(v___x_1094_, 7, v___x_988_);
v___x_1095_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1094_);
v___x_1096_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1096_, 0, v___x_1094_);
lean_ctor_set_uint64(v___x_1096_, sizeof(void*)*1, v___x_1095_);
lean_inc(v_customCanUnfoldPredicate_x3f_1089_);
lean_inc(v_synthPendingDepth_1088_);
lean_inc(v_defEqCtx_x3f_1087_);
lean_inc_ref(v_localInstances_1086_);
lean_inc_ref(v_lctx_1085_);
lean_inc(v_zetaDeltaSet_1084_);
v___x_1097_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1097_, 0, v___x_1096_);
lean_ctor_set(v___x_1097_, 1, v_zetaDeltaSet_1084_);
lean_ctor_set(v___x_1097_, 2, v_lctx_1085_);
lean_ctor_set(v___x_1097_, 3, v_localInstances_1086_);
lean_ctor_set(v___x_1097_, 4, v_defEqCtx_x3f_1087_);
lean_ctor_set(v___x_1097_, 5, v_synthPendingDepth_1088_);
lean_ctor_set(v___x_1097_, 6, v_customCanUnfoldPredicate_x3f_1089_);
lean_ctor_set_uint8(v___x_1097_, sizeof(void*)*7, v_trackZetaDelta_1083_);
lean_ctor_set_uint8(v___x_1097_, sizeof(void*)*7 + 1, v_univApprox_1090_);
lean_ctor_set_uint8(v___x_1097_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1091_);
lean_ctor_set_uint8(v___x_1097_, sizeof(void*)*7 + 3, v_cacheInferType_1092_);
lean_inc(v_a_1029_);
lean_inc(v___y_998_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_998_, v_a_1029_, v___x_1097_, v___y_994_, v___y_995_, v___y_996_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
lean_dec_ref_known(v___x_1097_, 7);
if (v___y_1099_ == 0)
{
uint8_t v___x_1100_; 
v___x_1100_ = lean_unbox(v___y_1098_);
lean_dec(v___y_1098_);
v_____do__lift_1034_ = v___x_1100_;
v___y_1035_ = v___y_989_;
v___y_1036_ = v___y_990_;
v___y_1037_ = v___y_991_;
v___y_1038_ = v___y_992_;
v___y_1039_ = v___y_993_;
v___y_1040_ = v___y_994_;
v___y_1041_ = v___y_995_;
v___y_1042_ = v___y_996_;
goto v___jp_1033_;
}
else
{
uint8_t v_tag_1101_; 
lean_del_object(v___x_1031_);
lean_dec(v_a_1029_);
lean_dec(v___y_1002_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_993_);
lean_dec(v___x_986_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_979_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1098_, v_tag_1101_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1104_; uint8_t v_foApprox_1105_; uint8_t v_ctxApprox_1106_; uint8_t v_quasiPatternApprox_1107_; uint8_t v_constApprox_1108_; uint8_t v_isDefEqStuckEx_1109_; uint8_t v_unificationHints_1110_; uint8_t v_proofIrrelevance_1111_; uint8_t v_offsetCnstrs_1112_; uint8_t v_transparency_1113_; uint8_t v_etaStruct_1114_; uint8_t v_univApprox_1115_; uint8_t v_iota_1116_; uint8_t v_beta_1117_; uint8_t v_proj_1118_; uint8_t v_zeta_1119_; uint8_t v_zetaDelta_1120_; uint8_t v_zetaUnused_1121_; uint8_t v_zetaHave_1122_; uint8_t v_canUnfoldPredicateConfig_1123_; uint8_t v_stringLitToCtor_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1192_; 
v___x_1104_ = l_Lean_Meta_Context_config(v___y_993_);
v_foApprox_1105_ = lean_ctor_get_uint8(v___x_1104_, 0);
v_ctxApprox_1106_ = lean_ctor_get_uint8(v___x_1104_, 1);
v_quasiPatternApprox_1107_ = lean_ctor_get_uint8(v___x_1104_, 2);
v_constApprox_1108_ = lean_ctor_get_uint8(v___x_1104_, 3);
v_isDefEqStuckEx_1109_ = lean_ctor_get_uint8(v___x_1104_, 4);
v_unificationHints_1110_ = lean_ctor_get_uint8(v___x_1104_, 5);
v_proofIrrelevance_1111_ = lean_ctor_get_uint8(v___x_1104_, 6);
v_offsetCnstrs_1112_ = lean_ctor_get_uint8(v___x_1104_, 8);
v_transparency_1113_ = lean_ctor_get_uint8(v___x_1104_, 9);
v_etaStruct_1114_ = lean_ctor_get_uint8(v___x_1104_, 10);
v_univApprox_1115_ = lean_ctor_get_uint8(v___x_1104_, 11);
v_iota_1116_ = lean_ctor_get_uint8(v___x_1104_, 12);
v_beta_1117_ = lean_ctor_get_uint8(v___x_1104_, 13);
v_proj_1118_ = lean_ctor_get_uint8(v___x_1104_, 14);
v_zeta_1119_ = lean_ctor_get_uint8(v___x_1104_, 15);
v_zetaDelta_1120_ = lean_ctor_get_uint8(v___x_1104_, 16);
v_zetaUnused_1121_ = lean_ctor_get_uint8(v___x_1104_, 17);
v_zetaHave_1122_ = lean_ctor_get_uint8(v___x_1104_, 18);
v_canUnfoldPredicateConfig_1123_ = lean_ctor_get_uint8(v___x_1104_, 19);
v_stringLitToCtor_1124_ = lean_ctor_get_uint8(v___x_1104_, 20);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___x_1104_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1126_ = v___x_1104_;
v_isShared_1127_ = v_isSharedCheck_1192_;
goto v_resetjp_1125_;
}
else
{
lean_dec(v___x_1104_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1192_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
uint8_t v___x_1128_; uint8_t v___x_1129_; 
v___x_1128_ = 2;
v___x_1129_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1113_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_object* v_keyedConfig_1130_; uint8_t v_trackZetaDelta_1131_; lean_object* v_zetaDeltaSet_1132_; lean_object* v_lctx_1133_; lean_object* v_localInstances_1134_; lean_object* v_defEqCtx_x3f_1135_; lean_object* v_synthPendingDepth_1136_; lean_object* v_customCanUnfoldPredicate_x3f_1137_; uint8_t v_univApprox_1138_; uint8_t v_inTypeClassResolution_1139_; uint8_t v_cacheInferType_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v_foApprox_1144_; uint8_t v_ctxApprox_1145_; uint8_t v_quasiPatternApprox_1146_; uint8_t v_constApprox_1147_; uint8_t v_isDefEqStuckEx_1148_; uint8_t v_unificationHints_1149_; uint8_t v_proofIrrelevance_1150_; uint8_t v_offsetCnstrs_1151_; uint8_t v_transparency_1152_; uint8_t v_etaStruct_1153_; uint8_t v_univApprox_1154_; uint8_t v_iota_1155_; uint8_t v_beta_1156_; uint8_t v_proj_1157_; uint8_t v_zeta_1158_; uint8_t v_zetaDelta_1159_; uint8_t v_zetaUnused_1160_; uint8_t v_zetaHave_1161_; uint8_t v_canUnfoldPredicateConfig_1162_; uint8_t v_stringLitToCtor_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1174_; 
lean_del_object(v___x_1126_);
v_keyedConfig_1130_ = lean_ctor_get(v___y_993_, 0);
v_trackZetaDelta_1131_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7);
v_zetaDeltaSet_1132_ = lean_ctor_get(v___y_993_, 1);
v_lctx_1133_ = lean_ctor_get(v___y_993_, 2);
v_localInstances_1134_ = lean_ctor_get(v___y_993_, 3);
v_defEqCtx_x3f_1135_ = lean_ctor_get(v___y_993_, 4);
v_synthPendingDepth_1136_ = lean_ctor_get(v___y_993_, 5);
v_customCanUnfoldPredicate_x3f_1137_ = lean_ctor_get(v___y_993_, 6);
v_univApprox_1138_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1139_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 2);
v_cacheInferType_1140_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1130_);
v___x_1141_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1128_, v_keyedConfig_1130_);
lean_inc(v_customCanUnfoldPredicate_x3f_1137_);
lean_inc(v_synthPendingDepth_1136_);
lean_inc(v_defEqCtx_x3f_1135_);
lean_inc_ref(v_localInstances_1134_);
lean_inc_ref(v_lctx_1133_);
lean_inc(v_zetaDeltaSet_1132_);
v___x_1142_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
lean_ctor_set(v___x_1142_, 1, v_zetaDeltaSet_1132_);
lean_ctor_set(v___x_1142_, 2, v_lctx_1133_);
lean_ctor_set(v___x_1142_, 3, v_localInstances_1134_);
lean_ctor_set(v___x_1142_, 4, v_defEqCtx_x3f_1135_);
lean_ctor_set(v___x_1142_, 5, v_synthPendingDepth_1136_);
lean_ctor_set(v___x_1142_, 6, v_customCanUnfoldPredicate_x3f_1137_);
lean_ctor_set_uint8(v___x_1142_, sizeof(void*)*7, v_trackZetaDelta_1131_);
lean_ctor_set_uint8(v___x_1142_, sizeof(void*)*7 + 1, v_univApprox_1138_);
lean_ctor_set_uint8(v___x_1142_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1139_);
lean_ctor_set_uint8(v___x_1142_, sizeof(void*)*7 + 3, v_cacheInferType_1140_);
v___x_1143_ = l_Lean_Meta_Context_config(v___x_1142_);
lean_dec_ref_known(v___x_1142_, 7);
v_foApprox_1144_ = lean_ctor_get_uint8(v___x_1143_, 0);
v_ctxApprox_1145_ = lean_ctor_get_uint8(v___x_1143_, 1);
v_quasiPatternApprox_1146_ = lean_ctor_get_uint8(v___x_1143_, 2);
v_constApprox_1147_ = lean_ctor_get_uint8(v___x_1143_, 3);
v_isDefEqStuckEx_1148_ = lean_ctor_get_uint8(v___x_1143_, 4);
v_unificationHints_1149_ = lean_ctor_get_uint8(v___x_1143_, 5);
v_proofIrrelevance_1150_ = lean_ctor_get_uint8(v___x_1143_, 6);
v_offsetCnstrs_1151_ = lean_ctor_get_uint8(v___x_1143_, 8);
v_transparency_1152_ = lean_ctor_get_uint8(v___x_1143_, 9);
v_etaStruct_1153_ = lean_ctor_get_uint8(v___x_1143_, 10);
v_univApprox_1154_ = lean_ctor_get_uint8(v___x_1143_, 11);
v_iota_1155_ = lean_ctor_get_uint8(v___x_1143_, 12);
v_beta_1156_ = lean_ctor_get_uint8(v___x_1143_, 13);
v_proj_1157_ = lean_ctor_get_uint8(v___x_1143_, 14);
v_zeta_1158_ = lean_ctor_get_uint8(v___x_1143_, 15);
v_zetaDelta_1159_ = lean_ctor_get_uint8(v___x_1143_, 16);
v_zetaUnused_1160_ = lean_ctor_get_uint8(v___x_1143_, 17);
v_zetaHave_1161_ = lean_ctor_get_uint8(v___x_1143_, 18);
v_canUnfoldPredicateConfig_1162_ = lean_ctor_get_uint8(v___x_1143_, 19);
v_stringLitToCtor_1163_ = lean_ctor_get_uint8(v___x_1143_, 20);
v_isSharedCheck_1174_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1174_ == 0)
{
v___x_1165_ = v___x_1143_;
v_isShared_1166_ = v_isSharedCheck_1174_;
goto v_resetjp_1164_;
}
else
{
lean_dec(v___x_1143_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1174_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1168_; 
if (v_isShared_1166_ == 0)
{
v___x_1168_ = v___x_1165_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 0, v_foApprox_1144_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 1, v_ctxApprox_1145_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 2, v_quasiPatternApprox_1146_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 3, v_constApprox_1147_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 4, v_isDefEqStuckEx_1148_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 5, v_unificationHints_1149_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 6, v_proofIrrelevance_1150_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 8, v_offsetCnstrs_1151_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 9, v_transparency_1152_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 10, v_etaStruct_1153_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 11, v_univApprox_1154_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 12, v_iota_1155_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 13, v_beta_1156_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 14, v_proj_1157_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 15, v_zeta_1158_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 16, v_zetaDelta_1159_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 17, v_zetaUnused_1160_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 18, v_zetaHave_1161_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 19, v_canUnfoldPredicateConfig_1162_);
lean_ctor_set_uint8(v_reuseFailAlloc_1173_, 20, v_stringLitToCtor_1163_);
v___x_1168_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
uint64_t v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
lean_ctor_set_uint8(v___x_1168_, 7, v___x_988_);
v___x_1169_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1168_);
v___x_1170_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1170_, 0, v___x_1168_);
lean_ctor_set_uint64(v___x_1170_, sizeof(void*)*1, v___x_1169_);
lean_inc(v_customCanUnfoldPredicate_x3f_1137_);
lean_inc(v_synthPendingDepth_1136_);
lean_inc(v_defEqCtx_x3f_1135_);
lean_inc_ref(v_localInstances_1134_);
lean_inc_ref(v_lctx_1133_);
lean_inc(v_zetaDeltaSet_1132_);
v___x_1171_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v_zetaDeltaSet_1132_);
lean_ctor_set(v___x_1171_, 2, v_lctx_1133_);
lean_ctor_set(v___x_1171_, 3, v_localInstances_1134_);
lean_ctor_set(v___x_1171_, 4, v_defEqCtx_x3f_1135_);
lean_ctor_set(v___x_1171_, 5, v_synthPendingDepth_1136_);
lean_ctor_set(v___x_1171_, 6, v_customCanUnfoldPredicate_x3f_1137_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*7, v_trackZetaDelta_1131_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*7 + 1, v_univApprox_1138_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1139_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*7 + 3, v_cacheInferType_1140_);
lean_inc(v_a_1029_);
lean_inc(v___y_998_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_998_, v_a_1029_, v___x_1171_, v___y_994_, v___y_995_, v___y_996_);
v___x_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1172_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1171_, 7);
v___y_1054_ = v___x_1172_;
goto v___jp_1053_;
}
}
}
else
{
uint8_t v_trackZetaDelta_1175_; lean_object* v_zetaDeltaSet_1176_; lean_object* v_lctx_1177_; lean_object* v_localInstances_1178_; lean_object* v_defEqCtx_x3f_1179_; lean_object* v_synthPendingDepth_1180_; lean_object* v_customCanUnfoldPredicate_x3f_1181_; uint8_t v_univApprox_1182_; uint8_t v_inTypeClassResolution_1183_; uint8_t v_cacheInferType_1184_; lean_object* v___x_1186_; 
v_trackZetaDelta_1175_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7);
v_zetaDeltaSet_1176_ = lean_ctor_get(v___y_993_, 1);
v_lctx_1177_ = lean_ctor_get(v___y_993_, 2);
v_localInstances_1178_ = lean_ctor_get(v___y_993_, 3);
v_defEqCtx_x3f_1179_ = lean_ctor_get(v___y_993_, 4);
v_synthPendingDepth_1180_ = lean_ctor_get(v___y_993_, 5);
v_customCanUnfoldPredicate_x3f_1181_ = lean_ctor_get(v___y_993_, 6);
v_univApprox_1182_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1183_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 2);
v_cacheInferType_1184_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*7 + 3);
if (v_isShared_1127_ == 0)
{
v___x_1186_ = v___x_1126_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 0, v_foApprox_1105_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 1, v_ctxApprox_1106_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 2, v_quasiPatternApprox_1107_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 3, v_constApprox_1108_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 4, v_isDefEqStuckEx_1109_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 5, v_unificationHints_1110_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 6, v_proofIrrelevance_1111_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 8, v_offsetCnstrs_1112_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 9, v_transparency_1113_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 10, v_etaStruct_1114_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 11, v_univApprox_1115_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 12, v_iota_1116_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 13, v_beta_1117_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 14, v_proj_1118_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 15, v_zeta_1119_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 16, v_zetaDelta_1120_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 17, v_zetaUnused_1121_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 18, v_zetaHave_1122_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 19, v_canUnfoldPredicateConfig_1123_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, 20, v_stringLitToCtor_1124_);
v___x_1186_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
uint64_t v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
lean_ctor_set_uint8(v___x_1186_, 7, v___x_988_);
v___x_1187_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1186_);
v___x_1188_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1188_, 0, v___x_1186_);
lean_ctor_set_uint64(v___x_1188_, sizeof(void*)*1, v___x_1187_);
lean_inc(v_customCanUnfoldPredicate_x3f_1181_);
lean_inc(v_synthPendingDepth_1180_);
lean_inc(v_defEqCtx_x3f_1179_);
lean_inc_ref(v_localInstances_1178_);
lean_inc_ref(v_lctx_1177_);
lean_inc(v_zetaDeltaSet_1176_);
v___x_1189_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v_zetaDeltaSet_1176_);
lean_ctor_set(v___x_1189_, 2, v_lctx_1177_);
lean_ctor_set(v___x_1189_, 3, v_localInstances_1178_);
lean_ctor_set(v___x_1189_, 4, v_defEqCtx_x3f_1179_);
lean_ctor_set(v___x_1189_, 5, v_synthPendingDepth_1180_);
lean_ctor_set(v___x_1189_, 6, v_customCanUnfoldPredicate_x3f_1181_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*7, v_trackZetaDelta_1175_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*7 + 1, v_univApprox_1182_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1183_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*7 + 3, v_cacheInferType_1184_);
lean_inc(v_a_1029_);
lean_inc(v___y_998_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_998_, v_a_1029_, v___x_1189_, v___y_994_, v___y_995_, v___y_996_);
v___x_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1190_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1189_, 7);
v___y_1054_ = v___x_1190_;
goto v___jp_1053_;
}
}
}
}
v___jp_1033_:
{
if (v_____do__lift_1034_ == 0)
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1049_; 
v___x_1043_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__1, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__1_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__1);
lean_inc_ref(v_a_982_);
v___x_1044_ = l_Lean_indentExpr(v_a_982_);
v___x_1045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1043_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___closed__3);
v___x_1047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1045_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set_tag(v___x_1031_, 1);
lean_ctor_set(v___x_1031_, 0, v___x_1047_);
v___x_1049_ = v___x_1031_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
lean_object* v___y_1050_; uint8_t v___y_1051_; 
lean_inc(v___y_1002_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_throwTypeMismatchError___redArg(v___x_1049_, v___y_998_, v_a_1029_, v___y_1002_, v___x_986_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
lean_dec_ref(v___x_1049_);
if (v___y_1051_ == 0)
{
lean_dec(v___y_1050_);
v___y_1005_ = v___y_1035_;
v___y_1006_ = v___y_1036_;
v___y_1007_ = v___y_1037_;
v___y_1008_ = v___y_1038_;
v___y_1009_ = v___y_1039_;
v___y_1010_ = v___y_1040_;
v___y_1011_ = v___y_1041_;
v___y_1012_ = v___y_1042_;
goto v___jp_1004_;
}
else
{
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1002_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_979_);
struct lean_results_1 _res = {v___y_1050_, v___y_1051_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1031_);
lean_dec(v_a_1029_);
lean_dec(v___y_998_);
lean_dec(v___x_986_);
v___y_1005_ = v___y_1035_;
v___y_1006_ = v___y_1036_;
v___y_1007_ = v___y_1037_;
v___y_1008_ = v___y_1038_;
v___y_1009_ = v___y_1039_;
v___y_1010_ = v___y_1040_;
v___y_1011_ = v___y_1041_;
v___y_1012_ = v___y_1042_;
goto v___jp_1004_;
}
}
v___jp_1053_:
{
if (lean_ptr_tag(v___y_1054_) == 0)
{
lean_object* v_a_1055_; uint8_t v___x_1056_; 
v_a_1055_ = lean_ctor_get(v___y_1054_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v___y_1054_, 1);
v___x_1056_ = lean_unbox(v_a_1055_);
lean_dec(v_a_1055_);
v_____do__lift_1034_ = v___x_1056_;
v___y_1035_ = v___y_989_;
v___y_1036_ = v___y_990_;
v___y_1037_ = v___y_991_;
v___y_1038_ = v___y_992_;
v___y_1039_ = v___y_993_;
v___y_1040_ = v___y_994_;
v___y_1041_ = v___y_995_;
v___y_1042_ = v___y_996_;
goto v___jp_1033_;
}
else
{
lean_object* v_a_1057_; uint8_t v_tag_1058_; 
lean_del_object(v___x_1031_);
lean_dec(v_a_1029_);
lean_dec(v___y_1002_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_993_);
lean_dec(v___x_986_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_979_);
v_a_1057_ = lean_ctor_get(v___y_1054_, 0);
lean_inc(v_a_1057_);
lean_dec_ref_known(v___y_1054_, 1);
v_tag_1058_ = 1;
struct lean_results_1 _res = {v_a_1057_, v_tag_1058_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1194_; uint8_t v_tag_1195_; 
lean_dec(v___y_1002_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_993_);
lean_dec(v___x_986_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_979_);
v_a_1194_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_a_1194_);
lean_dec_ref_known(v___x_1028_, 1);
v_tag_1195_ = 1;
struct lean_results_1 _res = {v_a_1194_, v_tag_1195_};
return _res;
}
}
else
{
lean_dec(v___y_1002_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_993_);
lean_dec(v___x_986_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_979_);
struct lean_results_1 _res = {v___y_1026_, v___y_1027_};
return _res;
}
v___jp_1004_:
{
lean_object* v___y_1013_; uint8_t v___y_1014_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v_a_982_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_object* v___y_1015_; uint8_t v___y_1016_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_filterOldMVars___redArg(v___y_1013_, v_mvarCounter_983_, v___y_1010_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
lean_dec(v___y_1013_);
if (v___y_1016_ == 0)
{
lean_object* v___y_1017_; uint8_t v___y_1018_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_logUnassignedAndAbort(v___y_1015_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
lean_dec(v___y_1015_);
if (v___y_1018_ == 0)
{
lean_object* v___y_1019_; uint8_t v___y_1020_; 
lean_dec(v___y_1017_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_pushGoal___redArg(v_a_979_, v___y_1006_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
if (v___y_1020_ == 0)
{
lean_object* v___x_1021_; lean_object* v___y_1022_; uint8_t v___y_1023_; 
lean_dec(v___y_1019_);
v___x_1021_ = l_Lean_Name_mkStr1(v___x_984_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_closeMainGoal___redArg(v___x_1021_, v___y_1002_, v___x_985_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
v___y_1022_ = _res.v0;
v___y_1023_ = _res.v1;
}
lean_dec_ref(v___y_1009_);
struct lean_results_1 _res = {v___y_1022_, v___y_1023_};
return _res;
}
else
{
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1002_);
lean_dec_ref(v___x_984_);
struct lean_results_1 _res = {v___y_1019_, v___y_1020_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1002_);
lean_dec_ref(v___x_984_);
lean_dec(v_a_979_);
struct lean_results_1 _res = {v___y_1017_, v___y_1018_};
return _res;
}
}
else
{
uint8_t v_tag_1024_; 
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1002_);
lean_dec_ref(v___x_984_);
lean_dec(v_a_979_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1024_};
return _res;
}
}
else
{
uint8_t v_tag_1025_; 
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1002_);
lean_dec_ref(v___x_984_);
lean_dec(v_a_979_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1025_};
return _res;
}
}
}
else
{
uint8_t v_tag_1196_; 
lean_dec(v___y_998_);
lean_dec_ref(v___y_993_);
lean_dec(v___x_986_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_979_);
v_tag_1196_ = 1;
struct lean_results_1 _res = {v___y_1002_, v_tag_1196_};
return _res;
}
}
else
{
uint8_t v_tag_1197_; 
lean_dec_ref(v___y_993_);
lean_dec(v___x_986_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_980_);
lean_dec(v_a_979_);
v_tag_1197_ = 1;
struct lean_results_1 _res = {v___y_998_, v_tag_1197_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___boxed(lean_object** _args){
lean_object* v_a_1198_ = _args[0];
lean_object* v_a_1199_ = _args[1];
lean_object* v___x_1200_ = _args[2];
lean_object* v_a_1201_ = _args[3];
lean_object* v_mvarCounter_1202_ = _args[4];
lean_object* v___x_1203_ = _args[5];
lean_object* v___x_1204_ = _args[6];
lean_object* v___x_1205_ = _args[7];
lean_object* v_useReducible_1206_ = _args[8];
lean_object* v___x_1207_ = _args[9];
lean_object* v___y_1208_ = _args[10];
lean_object* v___y_1209_ = _args[11];
lean_object* v___y_1210_ = _args[12];
lean_object* v___y_1211_ = _args[13];
lean_object* v___y_1212_ = _args[14];
lean_object* v___y_1213_ = _args[15];
lean_object* v___y_1214_ = _args[16];
lean_object* v___y_1215_ = _args[17];
lean_object* v___y_1216_ = _args[18];
_start:
{
uint8_t v___x_84423__boxed_1217_; uint8_t v___x_84426__boxed_1218_; uint8_t v_useReducible_boxed_1219_; uint8_t v___x_84428__boxed_1220_; lean_object* v_res_1221_; 
v___x_84423__boxed_1217_ = lean_unbox(v___x_1200_);
v___x_84426__boxed_1218_ = lean_unbox(v___x_1204_);
v_useReducible_boxed_1219_ = lean_unbox(v_useReducible_1206_);
v___x_84428__boxed_1220_ = lean_unbox(v___x_1207_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3(v_a_1198_, v_a_1199_, v___x_84423__boxed_1217_, v_a_1201_, v_mvarCounter_1202_, v___x_1203_, v___x_84426__boxed_1218_, v___x_1205_, v_useReducible_boxed_1219_, v___x_84428__boxed_1220_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec(v___y_1213_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v_mvarCounter_1202_);
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__4(lean_object* v_a_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v___x_1232_; lean_object* v_infoState_1233_; lean_object* v_env_1234_; lean_object* v_nextMacroScope_1235_; lean_object* v_ngen_1236_; lean_object* v_auxDeclNGen_1237_; lean_object* v_traceState_1238_; lean_object* v_cache_1239_; lean_object* v_recordedDeps_1240_; lean_object* v_messages_1241_; lean_object* v_snapshotTasks_1242_; lean_object* v___x_1244_; uint8_t v_isShared_1245_; uint8_t v_isSharedCheck_1263_; 
v___x_1232_ = lean_st_ref_take(v___y_1230_);
v_infoState_1233_ = lean_ctor_get(v___x_1232_, 8);
v_env_1234_ = lean_ctor_get(v___x_1232_, 0);
v_nextMacroScope_1235_ = lean_ctor_get(v___x_1232_, 1);
v_ngen_1236_ = lean_ctor_get(v___x_1232_, 2);
v_auxDeclNGen_1237_ = lean_ctor_get(v___x_1232_, 3);
v_traceState_1238_ = lean_ctor_get(v___x_1232_, 4);
v_cache_1239_ = lean_ctor_get(v___x_1232_, 5);
v_recordedDeps_1240_ = lean_ctor_get(v___x_1232_, 6);
v_messages_1241_ = lean_ctor_get(v___x_1232_, 7);
v_snapshotTasks_1242_ = lean_ctor_get(v___x_1232_, 9);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1244_ = v___x_1232_;
v_isShared_1245_ = v_isSharedCheck_1263_;
goto v_resetjp_1243_;
}
else
{
lean_inc(v_snapshotTasks_1242_);
lean_inc(v_infoState_1233_);
lean_inc(v_messages_1241_);
lean_inc(v_recordedDeps_1240_);
lean_inc(v_cache_1239_);
lean_inc(v_traceState_1238_);
lean_inc(v_auxDeclNGen_1237_);
lean_inc(v_ngen_1236_);
lean_inc(v_nextMacroScope_1235_);
lean_inc(v_env_1234_);
lean_dec(v___x_1232_);
v___x_1244_ = lean_box(0);
v_isShared_1245_ = v_isSharedCheck_1263_;
goto v_resetjp_1243_;
}
v_resetjp_1243_:
{
uint8_t v_enabled_1246_; lean_object* v_assignment_1247_; lean_object* v_lazyAssignment_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1261_; 
v_enabled_1246_ = lean_ctor_get_uint8(v_infoState_1233_, sizeof(void*)*3);
v_assignment_1247_ = lean_ctor_get(v_infoState_1233_, 0);
v_lazyAssignment_1248_ = lean_ctor_get(v_infoState_1233_, 1);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_infoState_1233_);
if (v_isSharedCheck_1261_ == 0)
{
lean_object* v_unused_1262_; 
v_unused_1262_ = lean_ctor_get(v_infoState_1233_, 2);
lean_dec(v_unused_1262_);
v___x_1250_ = v_infoState_1233_;
v_isShared_1251_ = v_isSharedCheck_1261_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_lazyAssignment_1248_);
lean_inc(v_assignment_1247_);
lean_dec(v_infoState_1233_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1261_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; lean_object* v___x_1254_; 
v___x_1252_ = lean_box(0);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 2, v_a_1222_);
v___x_1254_ = v___x_1250_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_assignment_1247_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_lazyAssignment_1248_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_a_1222_);
lean_ctor_set_uint8(v_reuseFailAlloc_1260_, sizeof(void*)*3, v_enabled_1246_);
v___x_1254_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1256_; 
if (v_isShared_1245_ == 0)
{
lean_ctor_set(v___x_1244_, 8, v___x_1254_);
v___x_1256_ = v___x_1244_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_env_1234_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v_nextMacroScope_1235_);
lean_ctor_set(v_reuseFailAlloc_1259_, 2, v_ngen_1236_);
lean_ctor_set(v_reuseFailAlloc_1259_, 3, v_auxDeclNGen_1237_);
lean_ctor_set(v_reuseFailAlloc_1259_, 4, v_traceState_1238_);
lean_ctor_set(v_reuseFailAlloc_1259_, 5, v_cache_1239_);
lean_ctor_set(v_reuseFailAlloc_1259_, 6, v_recordedDeps_1240_);
lean_ctor_set(v_reuseFailAlloc_1259_, 7, v_messages_1241_);
lean_ctor_set(v_reuseFailAlloc_1259_, 8, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1259_, 9, v_snapshotTasks_1242_);
v___x_1256_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
lean_object* v___x_1257_; uint8_t v_tag_1258_; 
v___x_1257_ = lean_st_ref_put(v___y_1230_, v___x_1256_);
v_tag_1258_ = 0;
struct lean_results_1 _res = {v___x_1252_, v_tag_1258_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__4___boxed(lean_object* v_a_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v_res_1274_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__4(v_a_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_);
v_res_1274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1274_, 0, _res.v0);
}
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
return v_res_1274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0(lean_object* v___y_1275_, lean_object* v_mkInfoTree_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v_a_1284_, lean_object* v_a_x3f_1285_){
_start:
{
lean_object* v___x_1287_; lean_object* v_infoState_1288_; lean_object* v_trees_1289_; lean_object* v___x_1290_; 
v___x_1287_ = lean_st_ref_get(v___y_1275_);
v_infoState_1288_ = lean_ctor_get(v___x_1287_, 8);
lean_inc_ref(v_infoState_1288_);
lean_dec(v___x_1287_);
v_trees_1289_ = lean_ctor_get(v_infoState_1288_, 2);
lean_inc_ref(v_trees_1289_);
lean_dec_ref(v_infoState_1288_);
lean_inc(v___y_1275_);
lean_inc_ref(v___y_1283_);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc_ref(v___y_1277_);
v___x_1290_ = lean_apply_10(v_mkInfoTree_1276_, v_trees_1289_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1275_, lean_box(0));
if (lean_ptr_tag(v___x_1290_) == 0)
{
lean_object* v_a_1291_; lean_object* v___x_1292_; lean_object* v_infoState_1293_; lean_object* v_env_1294_; lean_object* v_nextMacroScope_1295_; lean_object* v_ngen_1296_; lean_object* v_auxDeclNGen_1297_; lean_object* v_traceState_1298_; lean_object* v_cache_1299_; lean_object* v_recordedDeps_1300_; lean_object* v_messages_1301_; lean_object* v_snapshotTasks_1302_; lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1324_; 
v_a_1291_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_a_1291_);
lean_dec_ref_known(v___x_1290_, 1);
v___x_1292_ = lean_st_ref_take(v___y_1275_);
v_infoState_1293_ = lean_ctor_get(v___x_1292_, 8);
v_env_1294_ = lean_ctor_get(v___x_1292_, 0);
v_nextMacroScope_1295_ = lean_ctor_get(v___x_1292_, 1);
v_ngen_1296_ = lean_ctor_get(v___x_1292_, 2);
v_auxDeclNGen_1297_ = lean_ctor_get(v___x_1292_, 3);
v_traceState_1298_ = lean_ctor_get(v___x_1292_, 4);
v_cache_1299_ = lean_ctor_get(v___x_1292_, 5);
v_recordedDeps_1300_ = lean_ctor_get(v___x_1292_, 6);
v_messages_1301_ = lean_ctor_get(v___x_1292_, 7);
v_snapshotTasks_1302_ = lean_ctor_get(v___x_1292_, 9);
v_isSharedCheck_1324_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1304_ = v___x_1292_;
v_isShared_1305_ = v_isSharedCheck_1324_;
goto v_resetjp_1303_;
}
else
{
lean_inc(v_snapshotTasks_1302_);
lean_inc(v_infoState_1293_);
lean_inc(v_messages_1301_);
lean_inc(v_recordedDeps_1300_);
lean_inc(v_cache_1299_);
lean_inc(v_traceState_1298_);
lean_inc(v_auxDeclNGen_1297_);
lean_inc(v_ngen_1296_);
lean_inc(v_nextMacroScope_1295_);
lean_inc(v_env_1294_);
lean_dec(v___x_1292_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1324_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
uint8_t v_enabled_1306_; lean_object* v_assignment_1307_; lean_object* v_lazyAssignment_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1322_; 
v_enabled_1306_ = lean_ctor_get_uint8(v_infoState_1293_, sizeof(void*)*3);
v_assignment_1307_ = lean_ctor_get(v_infoState_1293_, 0);
v_lazyAssignment_1308_ = lean_ctor_get(v_infoState_1293_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_infoState_1293_);
if (v_isSharedCheck_1322_ == 0)
{
lean_object* v_unused_1323_; 
v_unused_1323_ = lean_ctor_get(v_infoState_1293_, 2);
lean_dec(v_unused_1323_);
v___x_1310_ = v_infoState_1293_;
v_isShared_1311_ = v_isSharedCheck_1322_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_lazyAssignment_1308_);
lean_inc(v_assignment_1307_);
lean_dec(v_infoState_1293_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1322_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1315_; 
v___x_1312_ = lean_box(0);
v___x_1313_ = l_Lean_PersistentArray_push___redArg(v_a_1284_, v_a_1291_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 2, v___x_1313_);
v___x_1315_ = v___x_1310_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v_assignment_1307_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_lazyAssignment_1308_);
lean_ctor_set(v_reuseFailAlloc_1321_, 2, v___x_1313_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*3, v_enabled_1306_);
v___x_1315_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
lean_object* v___x_1317_; 
if (v_isShared_1305_ == 0)
{
lean_ctor_set(v___x_1304_, 8, v___x_1315_);
v___x_1317_ = v___x_1304_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_env_1294_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v_nextMacroScope_1295_);
lean_ctor_set(v_reuseFailAlloc_1320_, 2, v_ngen_1296_);
lean_ctor_set(v_reuseFailAlloc_1320_, 3, v_auxDeclNGen_1297_);
lean_ctor_set(v_reuseFailAlloc_1320_, 4, v_traceState_1298_);
lean_ctor_set(v_reuseFailAlloc_1320_, 5, v_cache_1299_);
lean_ctor_set(v_reuseFailAlloc_1320_, 6, v_recordedDeps_1300_);
lean_ctor_set(v_reuseFailAlloc_1320_, 7, v_messages_1301_);
lean_ctor_set(v_reuseFailAlloc_1320_, 8, v___x_1315_);
lean_ctor_set(v_reuseFailAlloc_1320_, 9, v_snapshotTasks_1302_);
v___x_1317_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1318_; uint8_t v_tag_1319_; 
v___x_1318_ = lean_st_ref_put(v___y_1275_, v___x_1317_);
v_tag_1319_ = 0;
struct lean_results_1 _res = {v___x_1312_, v_tag_1319_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1325_; uint8_t v_tag_1326_; 
lean_dec_ref(v_a_1284_);
v_a_1325_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_a_1325_);
lean_dec_ref_known(v___x_1290_, 1);
v_tag_1326_ = 1;
struct lean_results_1 _res = {v_a_1325_, v_tag_1326_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0___boxed(lean_object* v___y_1327_, lean_object* v_mkInfoTree_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v_a_1336_, lean_object* v_a_x3f_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0(v___y_1327_, v_mkInfoTree_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v_a_1336_, v_a_x3f_1337_);
v_res_1339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1339_, 0, _res.v0);
}
lean_dec(v_a_x3f_1337_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1327_);
return v_res_1339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg(lean_object* v_x_1340_, lean_object* v_mkInfoTree_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v___x_1351_; lean_object* v_infoState_1352_; uint8_t v_enabled_1353_; 
v___x_1351_ = lean_st_ref_get(v___y_1349_);
v_infoState_1352_ = lean_ctor_get(v___x_1351_, 8);
lean_inc_ref(v_infoState_1352_);
lean_dec(v___x_1351_);
v_enabled_1353_ = lean_ctor_get_uint8(v_infoState_1352_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1352_);
if (v_enabled_1353_ == 0)
{
lean_object* v___x_1354_; 
lean_dec_ref(v_mkInfoTree_1341_);
lean_inc(v___y_1349_);
lean_inc_ref(v___y_1348_);
lean_inc(v___y_1347_);
lean_inc_ref(v___y_1346_);
lean_inc(v___y_1345_);
lean_inc_ref(v___y_1344_);
lean_inc(v___y_1343_);
lean_inc_ref(v___y_1342_);
v___x_1354_ = lean_apply_9(v_x_1340_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1354_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1354_);
lean_dec_ref(v___x_1354_);
return _res;
}
else
{
lean_object* v___y_1355_; uint8_t v___y_1356_; lean_object* v_r_1357_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg(v___y_1349_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
lean_inc(v___y_1349_);
lean_inc_ref(v___y_1348_);
lean_inc(v___y_1347_);
lean_inc_ref(v___y_1346_);
lean_inc(v___y_1345_);
lean_inc_ref(v___y_1344_);
lean_inc(v___y_1343_);
lean_inc_ref(v___y_1342_);
v_r_1357_ = lean_apply_9(v_x_1340_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, lean_box(0));
if (lean_ptr_tag(v_r_1357_) == 0)
{
lean_object* v_a_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1369_; 
v_a_1358_ = lean_ctor_get(v_r_1357_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v_r_1357_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1360_ = v_r_1357_;
v_isShared_1361_ = v_isSharedCheck_1369_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_a_1358_);
lean_dec(v_r_1357_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1369_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; 
lean_inc(v_a_1358_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set_tag(v___x_1360_, 1);
v___x_1363_ = v___x_1360_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_a_1358_);
v___x_1363_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
lean_object* v___y_1364_; uint8_t v___y_1365_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0(v___y_1349_, v_mkInfoTree_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1355_, v___x_1363_);
v___y_1364_ = _res.v0;
v___y_1365_ = _res.v1;
}
lean_dec_ref(v___x_1363_);
if (v___y_1365_ == 0)
{
uint8_t v_tag_1366_; 
lean_dec(v___y_1364_);
v_tag_1366_ = 0;
struct lean_results_1 _res = {v_a_1358_, v_tag_1366_};
return _res;
}
else
{
uint8_t v_tag_1367_; 
lean_dec(v_a_1358_);
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1364_, v_tag_1367_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1371_; lean_object* v___y_1372_; uint8_t v___y_1373_; 
v_a_1370_ = lean_ctor_get(v_r_1357_, 0);
lean_inc(v_a_1370_);
lean_dec_ref_known(v_r_1357_, 1);
v___x_1371_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___lam__0(v___y_1349_, v_mkInfoTree_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1355_, v___x_1371_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
uint8_t v_tag_1374_; 
lean_dec(v___y_1372_);
v_tag_1374_ = 1;
struct lean_results_1 _res = {v_a_1370_, v_tag_1374_};
return _res;
}
else
{
uint8_t v_tag_1375_; 
lean_dec(v_a_1370_);
v_tag_1375_ = 1;
struct lean_results_1 _res = {v___y_1372_, v_tag_1375_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg___boxed(lean_object* v_x_1376_, lean_object* v_mkInfoTree_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v_res_1387_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg(v_x_1376_, v_mkInfoTree_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
v_res_1387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1387_, 0, _res.v0);
}
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
return v_res_1387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg(lean_object* v_msg_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
lean_object* v_ref_1394_; lean_object* v___y_1395_; uint8_t v___y_1396_; lean_object* v___x_1397_; uint8_t v_tag_1398_; 
v_ref_1394_ = lean_ctor_get(v___y_1391_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__2(v_msg_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
lean_inc(v_ref_1394_);
v___x_1397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1397_, 0, v_ref_1394_);
lean_ctor_set(v___x_1397_, 1, v___y_1395_);
v_tag_1398_ = 1;
struct lean_results_1 _res = {v___x_1397_, v_tag_1398_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg___boxed(lean_object* v_msg_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v_res_1405_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg(v_msg_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_);
v_res_1405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1405_, 0, _res.v0);
}
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec_ref(v___y_1400_);
return v_res_1405_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg(lean_object* v_a_1406_, lean_object* v_x_1407_){
_start:
{
if (!lean_is_scalar(v_x_1407_))
{
lean_object* v_key_1409_; lean_object* v_tail_1410_; uint8_t v___x_1411_; 
v_key_1409_ = lean_ctor_get(v_x_1407_, 0);
v_tail_1410_ = lean_ctor_get(v_x_1407_, 2);
v___x_1411_ = lean_expr_eqv(v_key_1409_, v_a_1406_);
if (v___x_1411_ == 0)
{
v_x_1407_ = v_tail_1410_;
goto _start;
}
else
{
return v___x_1411_;
}
}
else
{
uint8_t v___x_1408_; 
v___x_1408_ = 0;
return v___x_1408_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg___boxed(lean_object* v_a_1413_, lean_object* v_x_1414_){
_start:
{
uint8_t v_res_1415_; lean_object* v_r_1416_; 
v_res_1415_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg(v_a_1413_, v_x_1414_);
lean_dec(v_x_1414_);
lean_dec_ref(v_a_1413_);
v_r_1416_ = lean_box(v_res_1415_);
return v_r_1416_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19_spec__23___redArg(lean_object* v_x_1417_, lean_object* v_x_1418_){
_start:
{
if (!lean_is_scalar(v_x_1418_))
{
lean_object* v_key_1419_; lean_object* v_value_1420_; lean_object* v_tail_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1444_; 
v_key_1419_ = lean_ctor_get(v_x_1418_, 0);
v_value_1420_ = lean_ctor_get(v_x_1418_, 1);
v_tail_1421_ = lean_ctor_get(v_x_1418_, 2);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_x_1418_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1423_ = v_x_1418_;
v_isShared_1424_ = v_isSharedCheck_1444_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_tail_1421_);
lean_inc(v_value_1420_);
lean_inc(v_key_1419_);
lean_dec(v_x_1418_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1444_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1425_; uint64_t v___x_1426_; uint64_t v___x_1427_; uint64_t v___x_1428_; uint64_t v_fold_1429_; uint64_t v___x_1430_; uint64_t v___x_1431_; uint64_t v___x_1432_; size_t v___x_1433_; size_t v___x_1434_; size_t v___x_1435_; size_t v___x_1436_; size_t v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1425_ = lean_array_get_size(v_x_1417_);
v___x_1426_ = l_Lean_Expr_hash(v_key_1419_);
v___x_1427_ = 32ULL;
v___x_1428_ = lean_uint64_shift_right(v___x_1426_, v___x_1427_);
v_fold_1429_ = lean_uint64_xor(v___x_1426_, v___x_1428_);
v___x_1430_ = 16ULL;
v___x_1431_ = lean_uint64_shift_right(v_fold_1429_, v___x_1430_);
v___x_1432_ = lean_uint64_xor(v_fold_1429_, v___x_1431_);
v___x_1433_ = lean_uint64_to_usize(v___x_1432_);
v___x_1434_ = lean_usize_of_nat(v___x_1425_);
v___x_1435_ = ((size_t)1ULL);
v___x_1436_ = lean_usize_sub(v___x_1434_, v___x_1435_);
v___x_1437_ = lean_usize_land(v___x_1433_, v___x_1436_);
v___x_1438_ = lean_array_uget_borrowed(v_x_1417_, v___x_1437_);
lean_inc(v___x_1438_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 2, v___x_1438_);
v___x_1440_ = v___x_1423_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_key_1419_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v_value_1420_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_array_uset(v_x_1417_, v___x_1437_, v___x_1440_);
v_x_1417_ = v___x_1441_;
v_x_1418_ = v_tail_1421_;
goto _start;
}
}
}
else
{
return v_x_1417_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19___redArg(lean_object* v_i_1445_, lean_object* v_source_1446_, lean_object* v_target_1447_){
_start:
{
lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1448_ = lean_array_get_size(v_source_1446_);
v___x_1449_ = lean_nat_dec_lt(v_i_1445_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_dec_ref(v_source_1446_);
lean_dec(v_i_1445_);
return v_target_1447_;
}
else
{
lean_object* v_xs_1450_; lean_object* v_es_1451_; lean_object* v___x_1452_; lean_object* v_source_1453_; lean_object* v_target_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v_xs_1450_ = lean_ensure_exclusive_array(v_source_1446_);
v_es_1451_ = lean_array_fget_borrowed(v_xs_1450_, v_i_1445_);
v___x_1452_ = lean_box(0);
v_source_1453_ = lean_array_fset_exclusive_no_dec(v_xs_1450_, v_i_1445_, v___x_1452_);
v_target_1454_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19_spec__23___redArg(v_target_1447_, v_es_1451_);
v___x_1455_ = lean_unsigned_to_nat(1u);
v___x_1456_ = lean_nat_add(v_i_1445_, v___x_1455_);
lean_dec(v_i_1445_);
v_i_1445_ = v___x_1456_;
v_source_1446_ = v_source_1453_;
v_target_1447_ = v_target_1454_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17___redArg(lean_object* v_data_1458_){
_start:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v_nbuckets_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1459_ = lean_array_get_size(v_data_1458_);
v___x_1460_ = lean_unsigned_to_nat(2u);
v_nbuckets_1461_ = lean_nat_mul(v___x_1459_, v___x_1460_);
v___x_1462_ = lean_unsigned_to_nat(0u);
v___x_1463_ = lean_box(0);
v___x_1464_ = lean_mk_array(v_nbuckets_1461_, v___x_1463_);
v___x_1465_ = lean_array_propagate_mark(v_data_1458_, v___x_1464_);
v___x_1466_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19___redArg(v___x_1462_, v_data_1458_, v___x_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11___redArg(lean_object* v_m_1467_, lean_object* v_a_1468_, lean_object* v_b_1469_){
_start:
{
lean_object* v_size_1470_; lean_object* v_buckets_1471_; lean_object* v___x_1472_; uint64_t v___x_1473_; uint64_t v___x_1474_; uint64_t v___x_1475_; uint64_t v_fold_1476_; uint64_t v___x_1477_; uint64_t v___x_1478_; uint64_t v___x_1479_; size_t v___x_1480_; size_t v___x_1481_; size_t v___x_1482_; size_t v___x_1483_; size_t v___x_1484_; lean_object* v_bkt_1485_; uint8_t v___x_1486_; 
v_size_1470_ = lean_ctor_get(v_m_1467_, 0);
v_buckets_1471_ = lean_ctor_get(v_m_1467_, 1);
v___x_1472_ = lean_array_get_size(v_buckets_1471_);
v___x_1473_ = l_Lean_Expr_hash(v_a_1468_);
v___x_1474_ = 32ULL;
v___x_1475_ = lean_uint64_shift_right(v___x_1473_, v___x_1474_);
v_fold_1476_ = lean_uint64_xor(v___x_1473_, v___x_1475_);
v___x_1477_ = 16ULL;
v___x_1478_ = lean_uint64_shift_right(v_fold_1476_, v___x_1477_);
v___x_1479_ = lean_uint64_xor(v_fold_1476_, v___x_1478_);
v___x_1480_ = lean_uint64_to_usize(v___x_1479_);
v___x_1481_ = lean_usize_of_nat(v___x_1472_);
v___x_1482_ = ((size_t)1ULL);
v___x_1483_ = lean_usize_sub(v___x_1481_, v___x_1482_);
v___x_1484_ = lean_usize_land(v___x_1480_, v___x_1483_);
v_bkt_1485_ = lean_array_uget_borrowed(v_buckets_1471_, v___x_1484_);
v___x_1486_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg(v_a_1468_, v_bkt_1485_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1507_; 
lean_inc_ref(v_buckets_1471_);
lean_inc(v_size_1470_);
v_isSharedCheck_1507_ = !lean_is_exclusive(v_m_1467_);
if (v_isSharedCheck_1507_ == 0)
{
lean_object* v_unused_1508_; lean_object* v_unused_1509_; 
v_unused_1508_ = lean_ctor_get(v_m_1467_, 1);
lean_dec(v_unused_1508_);
v_unused_1509_ = lean_ctor_get(v_m_1467_, 0);
lean_dec(v_unused_1509_);
v___x_1488_ = v_m_1467_;
v_isShared_1489_ = v_isSharedCheck_1507_;
goto v_resetjp_1487_;
}
else
{
lean_dec(v_m_1467_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1507_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1490_; lean_object* v_size_x27_1491_; lean_object* v___x_1492_; lean_object* v_buckets_x27_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1490_ = lean_unsigned_to_nat(1u);
v_size_x27_1491_ = lean_nat_add(v_size_1470_, v___x_1490_);
lean_dec(v_size_1470_);
lean_inc(v_bkt_1485_);
v___x_1492_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1492_, 0, v_a_1468_);
lean_ctor_set(v___x_1492_, 1, v_b_1469_);
lean_ctor_set(v___x_1492_, 2, v_bkt_1485_);
v_buckets_x27_1493_ = lean_array_uset(v_buckets_1471_, v___x_1484_, v___x_1492_);
v___x_1494_ = lean_unsigned_to_nat(4u);
v___x_1495_ = lean_nat_mul(v_size_x27_1491_, v___x_1494_);
v___x_1496_ = lean_unsigned_to_nat(3u);
v___x_1497_ = lean_nat_div(v___x_1495_, v___x_1496_);
lean_dec(v___x_1495_);
v___x_1498_ = lean_array_get_size(v_buckets_x27_1493_);
v___x_1499_ = lean_nat_dec_le(v___x_1497_, v___x_1498_);
lean_dec(v___x_1497_);
if (v___x_1499_ == 0)
{
lean_object* v_val_1500_; lean_object* v___x_1502_; 
v_val_1500_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17___redArg(v_buckets_x27_1493_);
if (v_isShared_1489_ == 0)
{
lean_ctor_set(v___x_1488_, 1, v_val_1500_);
lean_ctor_set(v___x_1488_, 0, v_size_x27_1491_);
v___x_1502_ = v___x_1488_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v_size_x27_1491_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v_val_1500_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
return v___x_1502_;
}
}
else
{
lean_object* v___x_1505_; 
if (v_isShared_1489_ == 0)
{
lean_ctor_set(v___x_1488_, 1, v_buckets_x27_1493_);
lean_ctor_set(v___x_1488_, 0, v_size_x27_1491_);
v___x_1505_ = v___x_1488_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v_size_x27_1491_);
lean_ctor_set(v_reuseFailAlloc_1506_, 1, v_buckets_x27_1493_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
else
{
lean_dec(v_b_1469_);
lean_dec_ref(v_a_1468_);
return v_m_1467_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg(lean_object* v_mvarId_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v___x_1514_; lean_object* v_mctx_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; uint8_t v_tag_1519_; 
v___x_1514_ = lean_st_ref_get(v___y_1512_);
v_mctx_1515_ = lean_ctor_get(v___x_1514_, 0);
lean_inc_ref(v_mctx_1515_);
lean_dec(v___x_1514_);
v___x_1516_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_1515_, v_mvarId_1510_);
lean_dec_ref(v_mctx_1515_);
v___x_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
lean_ctor_set(v___x_1518_, 1, v___y_1511_);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v___x_1518_, v_tag_1519_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg___boxed(lean_object* v_mvarId_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
lean_object* v_res_1524_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg(v_mvarId_1520_, v___y_1521_, v___y_1522_);
v_res_1524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1524_, 0, _res.v0);
}
lean_dec(v___y_1522_);
lean_dec(v_mvarId_1520_);
return v_res_1524_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg(lean_object* v_mvarId_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v___x_1529_; lean_object* v_mctx_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; uint8_t v_tag_1534_; 
v___x_1529_ = lean_st_ref_get(v___y_1527_);
v_mctx_1530_ = lean_ctor_get(v___x_1529_, 0);
lean_inc_ref(v_mctx_1530_);
lean_dec(v___x_1529_);
v___x_1531_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_1530_, v_mvarId_1525_);
lean_dec_ref(v_mctx_1530_);
v___x_1532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
v___x_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v___y_1526_);
v_tag_1534_ = 0;
struct lean_results_1 _res = {v___x_1533_, v_tag_1534_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg___boxed(lean_object* v_mvarId_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
lean_object* v_res_1539_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg(v_mvarId_1535_, v___y_1536_, v___y_1537_);
v_res_1539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1539_, 0, _res.v0);
}
lean_dec(v___y_1537_);
lean_dec(v_mvarId_1535_);
return v_res_1539_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg(lean_object* v_m_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v_buckets_1542_; lean_object* v___x_1543_; uint64_t v___x_1544_; uint64_t v___x_1545_; uint64_t v___x_1546_; uint64_t v_fold_1547_; uint64_t v___x_1548_; uint64_t v___x_1549_; uint64_t v___x_1550_; size_t v___x_1551_; size_t v___x_1552_; size_t v___x_1553_; size_t v___x_1554_; size_t v___x_1555_; lean_object* v___x_1556_; uint8_t v___x_1557_; 
v_buckets_1542_ = lean_ctor_get(v_m_1540_, 1);
v___x_1543_ = lean_array_get_size(v_buckets_1542_);
v___x_1544_ = l_Lean_Expr_hash(v_a_1541_);
v___x_1545_ = 32ULL;
v___x_1546_ = lean_uint64_shift_right(v___x_1544_, v___x_1545_);
v_fold_1547_ = lean_uint64_xor(v___x_1544_, v___x_1546_);
v___x_1548_ = 16ULL;
v___x_1549_ = lean_uint64_shift_right(v_fold_1547_, v___x_1548_);
v___x_1550_ = lean_uint64_xor(v_fold_1547_, v___x_1549_);
v___x_1551_ = lean_uint64_to_usize(v___x_1550_);
v___x_1552_ = lean_usize_of_nat(v___x_1543_);
v___x_1553_ = ((size_t)1ULL);
v___x_1554_ = lean_usize_sub(v___x_1552_, v___x_1553_);
v___x_1555_ = lean_usize_land(v___x_1551_, v___x_1554_);
v___x_1556_ = lean_array_uget_borrowed(v_buckets_1542_, v___x_1555_);
v___x_1557_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg(v_a_1541_, v___x_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg___boxed(lean_object* v_m_1558_, lean_object* v_a_1559_){
_start:
{
uint8_t v_res_1560_; lean_object* v_r_1561_; 
v_res_1560_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg(v_m_1558_, v_a_1559_);
lean_dec_ref(v_a_1559_);
lean_dec_ref(v_m_1558_);
v_r_1561_ = lean_box(v_res_1560_);
return v_r_1561_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(lean_object* v_mvarId_1566_, lean_object* v_e_1567_, lean_object* v_a_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
lean_object* v_d_1579_; lean_object* v_b_1580_; lean_object* v___y_1581_; uint8_t v___x_1588_; 
v___x_1588_ = l_Lean_Expr_hasExprMVar(v_e_1567_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v_tag_1591_; 
lean_dec_ref(v_e_1567_);
v___x_1589_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0));
v___x_1590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
lean_ctor_set(v___x_1590_, 1, v_a_1568_);
v_tag_1591_ = 0;
struct lean_results_1 _res = {v___x_1590_, v_tag_1591_};
return _res;
}
else
{
uint8_t v___x_1592_; 
v___x_1592_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg(v_a_1568_, v_e_1567_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = lean_box(0);
lean_inc_ref(v_e_1567_);
v___x_1594_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11___redArg(v_a_1568_, v_e_1567_, v___x_1593_);
switch(lean_ptr_tag(v_e_1567_))
{
case 11:
{
lean_object* v_struct_1595_; 
v_struct_1595_ = lean_ctor_get(v_e_1567_, 2);
lean_inc_ref(v_struct_1595_);
lean_dec_ref_known(v_e_1567_, 3);
v_e_1567_ = v_struct_1595_;
v_a_1568_ = v___x_1594_;
goto _start;
}
case 7:
{
lean_object* v_binderType_1598_; lean_object* v_body_1599_; 
v_binderType_1598_ = lean_ctor_get(v_e_1567_, 1);
lean_inc_ref(v_binderType_1598_);
v_body_1599_ = lean_ctor_get(v_e_1567_, 2);
lean_inc_ref(v_body_1599_);
lean_dec_ref_known(v_e_1567_, 3);
v_d_1579_ = v_binderType_1598_;
v_b_1580_ = v_body_1599_;
v___y_1581_ = v___x_1594_;
goto v___jp_1578_;
}
case 6:
{
lean_object* v_binderType_1600_; lean_object* v_body_1601_; 
v_binderType_1600_ = lean_ctor_get(v_e_1567_, 1);
lean_inc_ref(v_binderType_1600_);
v_body_1601_ = lean_ctor_get(v_e_1567_, 2);
lean_inc_ref(v_body_1601_);
lean_dec_ref_known(v_e_1567_, 3);
v_d_1579_ = v_binderType_1600_;
v_b_1580_ = v_body_1601_;
v___y_1581_ = v___x_1594_;
goto v___jp_1578_;
}
case 8:
{
lean_object* v_type_1602_; lean_object* v_value_1603_; lean_object* v_body_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; 
v_type_1602_ = lean_ctor_get(v_e_1567_, 1);
lean_inc_ref(v_type_1602_);
v_value_1603_ = lean_ctor_get(v_e_1567_, 2);
lean_inc_ref(v_value_1603_);
v_body_1604_ = lean_ctor_get(v_e_1567_, 3);
lean_inc_ref(v_body_1604_);
lean_dec_ref_known(v_e_1567_, 4);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1566_, v_type_1602_, v___x_1594_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1605_ = _res.v0;
v___y_1606_ = _res.v1;
}
if (v___y_1606_ == 0)
{
lean_object* v_fst_1607_; 
v_fst_1607_ = lean_ctor_get(v___y_1605_, 0);
if (lean_obj_tag(v_fst_1607_) == 0)
{
lean_dec_ref(v_body_1604_);
lean_dec_ref(v_value_1603_);
struct lean_results_1 _res = {v___y_1605_, v___y_1606_};
return _res;
}
else
{
lean_object* v_snd_1608_; lean_object* v___y_1609_; uint8_t v___y_1610_; 
v_snd_1608_ = lean_ctor_get(v___y_1605_, 1);
lean_inc(v_snd_1608_);
lean_dec(v___y_1605_);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1566_, v_value_1603_, v_snd_1608_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1609_ = _res.v0;
v___y_1610_ = _res.v1;
}
if (v___y_1610_ == 0)
{
lean_object* v_fst_1611_; 
v_fst_1611_ = lean_ctor_get(v___y_1609_, 0);
if (lean_obj_tag(v_fst_1611_) == 0)
{
lean_dec_ref(v_body_1604_);
struct lean_results_1 _res = {v___y_1609_, v___y_1610_};
return _res;
}
else
{
lean_object* v_snd_1612_; 
v_snd_1612_ = lean_ctor_get(v___y_1609_, 1);
lean_inc(v_snd_1612_);
lean_dec(v___y_1609_);
v_e_1567_ = v_body_1604_;
v_a_1568_ = v_snd_1612_;
goto _start;
}
}
else
{
lean_dec_ref(v_body_1604_);
struct lean_results_1 _res = {v___y_1609_, v___y_1610_};
return _res;
}
}
}
else
{
lean_dec_ref(v_body_1604_);
lean_dec_ref(v_value_1603_);
struct lean_results_1 _res = {v___y_1605_, v___y_1606_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1615_; 
v_expr_1615_ = lean_ctor_get(v_e_1567_, 1);
lean_inc_ref(v_expr_1615_);
lean_dec_ref_known(v_e_1567_, 2);
v_e_1567_ = v_expr_1615_;
v_a_1568_ = v___x_1594_;
goto _start;
}
case 5:
{
lean_object* v_fn_1618_; lean_object* v_arg_1619_; lean_object* v___y_1620_; uint8_t v___y_1621_; 
v_fn_1618_ = lean_ctor_get(v_e_1567_, 0);
lean_inc_ref(v_fn_1618_);
v_arg_1619_ = lean_ctor_get(v_e_1567_, 1);
lean_inc_ref(v_arg_1619_);
lean_dec_ref_known(v_e_1567_, 2);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1566_, v_fn_1618_, v___x_1594_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1620_ = _res.v0;
v___y_1621_ = _res.v1;
}
if (v___y_1621_ == 0)
{
lean_object* v_fst_1622_; 
v_fst_1622_ = lean_ctor_get(v___y_1620_, 0);
if (lean_obj_tag(v_fst_1622_) == 0)
{
lean_dec_ref(v_arg_1619_);
struct lean_results_1 _res = {v___y_1620_, v___y_1621_};
return _res;
}
else
{
lean_object* v_snd_1623_; 
v_snd_1623_ = lean_ctor_get(v___y_1620_, 1);
lean_inc(v_snd_1623_);
lean_dec(v___y_1620_);
v_e_1567_ = v_arg_1619_;
v_a_1568_ = v_snd_1623_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1619_);
struct lean_results_1 _res = {v___y_1620_, v___y_1621_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_1626_; 
v_mvarId_1626_ = lean_ctor_get(v_e_1567_, 0);
lean_inc(v_mvarId_1626_);
lean_dec_ref_known(v_e_1567_, 1);
return l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12(v_mvarId_1566_, v_mvarId_1626_, v___x_1594_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
}
default: 
{
lean_object* v___x_1629_; lean_object* v___x_1630_; uint8_t v_tag_1631_; 
lean_dec_ref(v_e_1567_);
v___x_1629_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0));
v___x_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
lean_ctor_set(v___x_1630_, 1, v___x_1594_);
v_tag_1631_ = 0;
struct lean_results_1 _res = {v___x_1630_, v_tag_1631_};
return _res;
}
}
}
else
{
lean_object* v___x_1632_; lean_object* v___x_1633_; uint8_t v_tag_1634_; 
lean_dec_ref(v_e_1567_);
v___x_1632_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0));
v___x_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1632_);
lean_ctor_set(v___x_1633_, 1, v_a_1568_);
v_tag_1634_ = 0;
struct lean_results_1 _res = {v___x_1633_, v_tag_1634_};
return _res;
}
}
v___jp_1578_:
{
lean_object* v___y_1582_; uint8_t v___y_1583_; 
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1566_, v_d_1579_, v___y_1581_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
lean_object* v_fst_1584_; 
v_fst_1584_ = lean_ctor_get(v___y_1582_, 0);
if (lean_obj_tag(v_fst_1584_) == 0)
{
lean_dec_ref(v_b_1580_);
struct lean_results_1 _res = {v___y_1582_, v___y_1583_};
return _res;
}
else
{
lean_object* v_snd_1585_; 
v_snd_1585_ = lean_ctor_get(v___y_1582_, 1);
lean_inc(v_snd_1585_);
lean_dec(v___y_1582_);
v_e_1567_ = v_b_1580_;
v_a_1568_ = v_snd_1585_;
goto _start;
}
}
else
{
lean_dec_ref(v_b_1580_);
struct lean_results_1 _res = {v___y_1582_, v___y_1583_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12(lean_object* v_mvarId_1635_, lean_object* v_mvarId_x27_1636_, lean_object* v_a_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_){
_start:
{
uint8_t v___x_1647_; 
v___x_1647_ = l_Lean_instBEqMVarId_beq(v_mvarId_1635_, v_mvarId_x27_1636_);
if (v___x_1647_ == 0)
{
lean_object* v___y_1648_; uint8_t v___y_1649_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg(v_mvarId_x27_1636_, v_a_1637_, v___y_1643_);
v___y_1648_ = _res.v0;
v___y_1649_ = _res.v1;
}
if (v___y_1649_ == 0)
{
lean_object* v_fst_1650_; 
v_fst_1650_ = lean_ctor_get(v___y_1648_, 0);
lean_inc(v_fst_1650_);
if (lean_obj_tag(v_fst_1650_) == 0)
{
lean_object* v_snd_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1667_; 
lean_dec(v_mvarId_x27_1636_);
v_snd_1651_ = lean_ctor_get(v___y_1648_, 1);
v_isSharedCheck_1667_ = !lean_is_exclusive(v___y_1648_);
if (v_isSharedCheck_1667_ == 0)
{
lean_object* v_unused_1668_; 
v_unused_1668_ = lean_ctor_get(v___y_1648_, 0);
lean_dec(v_unused_1668_);
v___x_1653_ = v___y_1648_;
v_isShared_1654_ = v_isSharedCheck_1667_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_snd_1651_);
lean_dec(v___y_1648_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1667_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v_a_1655_; lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1666_; 
v_a_1655_ = lean_ctor_get(v_fst_1650_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v_fst_1650_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1657_ = v_fst_1650_;
v_isShared_1658_ = v_isSharedCheck_1666_;
goto v_resetjp_1656_;
}
else
{
lean_inc(v_a_1655_);
lean_dec(v_fst_1650_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1666_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1660_; 
if (v_isShared_1658_ == 0)
{
v___x_1660_ = v___x_1657_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_a_1655_);
v___x_1660_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
lean_object* v___x_1662_; 
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 0, v___x_1660_);
v___x_1662_ = v___x_1653_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v___x_1660_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v_snd_1651_);
v___x_1662_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
uint8_t v_tag_1663_; 
v_tag_1663_ = 0;
struct lean_results_1 _res = {v___x_1662_, v_tag_1663_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1669_; 
v_a_1669_ = lean_ctor_get(v_fst_1650_, 0);
lean_inc(v_a_1669_);
lean_dec_ref_known(v_fst_1650_, 1);
if (!lean_is_scalar(v_a_1669_))
{
lean_object* v_snd_1710_; lean_object* v_val_1711_; 
lean_dec(v_mvarId_x27_1636_);
v_snd_1710_ = lean_ctor_get(v___y_1648_, 1);
lean_inc(v_snd_1710_);
lean_dec(v___y_1648_);
v_val_1711_ = lean_ctor_get(v_a_1669_, 0);
lean_inc(v_val_1711_);
lean_dec_ref_known(v_a_1669_, 1);
return l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1635_, v_val_1711_, v_snd_1710_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
}
else
{
lean_object* v_snd_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; 
v_snd_1670_ = lean_ctor_get(v___y_1648_, 1);
lean_inc(v_snd_1670_);
lean_dec(v___y_1648_);
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg(v_mvarId_x27_1636_, v_snd_1670_, v___y_1643_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
lean_dec(v_mvarId_x27_1636_);
if (v___y_1672_ == 0)
{
lean_object* v_fst_1673_; 
v_fst_1673_ = lean_ctor_get(v___y_1671_, 0);
lean_inc(v_fst_1673_);
if (lean_obj_tag(v_fst_1673_) == 0)
{
lean_object* v_snd_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1690_; 
v_snd_1674_ = lean_ctor_get(v___y_1671_, 1);
v_isSharedCheck_1690_ = !lean_is_exclusive(v___y_1671_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; 
v_unused_1691_ = lean_ctor_get(v___y_1671_, 0);
lean_dec(v_unused_1691_);
v___x_1676_ = v___y_1671_;
v_isShared_1677_ = v_isSharedCheck_1690_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_snd_1674_);
lean_dec(v___y_1671_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1690_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v_a_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1689_; 
v_a_1678_ = lean_ctor_get(v_fst_1673_, 0);
v_isSharedCheck_1689_ = !lean_is_exclusive(v_fst_1673_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1680_ = v_fst_1673_;
v_isShared_1681_ = v_isSharedCheck_1689_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_a_1678_);
lean_dec(v_fst_1673_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1689_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1683_; 
if (v_isShared_1681_ == 0)
{
v___x_1683_ = v___x_1680_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v_a_1678_);
v___x_1683_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
lean_object* v___x_1685_; 
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 0, v___x_1683_);
v___x_1685_ = v___x_1676_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v___x_1683_);
lean_ctor_set(v_reuseFailAlloc_1687_, 1, v_snd_1674_);
v___x_1685_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
uint8_t v_tag_1686_; 
v_tag_1686_ = 0;
struct lean_results_1 _res = {v___x_1685_, v_tag_1686_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1692_; 
v_a_1692_ = lean_ctor_get(v_fst_1673_, 0);
lean_inc(v_a_1692_);
lean_dec_ref_known(v_fst_1673_, 1);
if (!lean_is_scalar(v_a_1692_))
{
lean_object* v_val_1704_; lean_object* v_snd_1705_; lean_object* v_mvarIdPending_1706_; 
v_val_1704_ = lean_ctor_get(v_a_1692_, 0);
lean_inc(v_val_1704_);
lean_dec_ref_known(v_a_1692_, 1);
v_snd_1705_ = lean_ctor_get(v___y_1671_, 1);
lean_inc(v_snd_1705_);
lean_dec(v___y_1671_);
v_mvarIdPending_1706_ = lean_ctor_get(v_val_1704_, 1);
lean_inc(v_mvarIdPending_1706_);
lean_dec(v_val_1704_);
v_mvarId_x27_1636_ = v_mvarIdPending_1706_;
v_a_1637_ = v_snd_1705_;
goto _start;
}
else
{
lean_object* v_snd_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1702_; 
v_snd_1693_ = lean_ctor_get(v___y_1671_, 1);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___y_1671_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; 
v_unused_1703_ = lean_ctor_get(v___y_1671_, 0);
lean_dec(v_unused_1703_);
v___x_1695_ = v___y_1671_;
v_isShared_1696_ = v_isSharedCheck_1702_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_snd_1693_);
lean_dec(v___y_1671_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1702_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1697_; lean_object* v___x_1699_; 
v___x_1697_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__0));
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 0, v___x_1697_);
v___x_1699_ = v___x_1695_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1697_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_snd_1693_);
v___x_1699_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
uint8_t v_tag_1700_; 
v_tag_1700_ = 0;
struct lean_results_1 _res = {v___x_1699_, v_tag_1700_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1709_; 
v_tag_1709_ = 1;
struct lean_results_1 _res = {v___y_1671_, v_tag_1709_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1714_; 
lean_dec(v_mvarId_x27_1636_);
v_tag_1714_ = 1;
struct lean_results_1 _res = {v___y_1648_, v_tag_1714_};
return _res;
}
}
else
{
lean_object* v___x_1715_; lean_object* v___x_1716_; uint8_t v_tag_1717_; 
lean_dec(v_mvarId_x27_1636_);
v___x_1715_ = ((lean_object*)(l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___closed__1));
v___x_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1715_);
lean_ctor_set(v___x_1716_, 1, v_a_1637_);
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1716_, v_tag_1717_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12___boxed(lean_object* v_mvarId_1718_, lean_object* v_mvarId_x27_1719_, lean_object* v_a_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12(v_mvarId_1718_, v_mvarId_x27_1719_, v_a_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
lean_dec(v___y_1726_);
lean_dec_ref(v___y_1725_);
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v_mvarId_1718_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6___boxed(lean_object* v_mvarId_1731_, lean_object* v_e_1732_, lean_object* v_a_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
lean_object* v_res_1743_; 
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1731_, v_e_1732_, v_a_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_);
v_res_1743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1743_, 0, _res.v0);
}
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1738_);
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec(v_mvarId_1731_);
return v_res_1743_;
}
}
static lean_object* _init_l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1744_ = lean_box(0);
v___x_1745_ = lean_unsigned_to_nat(16u);
v___x_1746_ = lean_mk_array(v___x_1745_, v___x_1744_);
return v___x_1746_;
}
}
static lean_object* _init_l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1747_ = lean_obj_once(&l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__0, &l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__0_once, _init_l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__0);
v___x_1748_ = lean_unsigned_to_nat(0u);
v___x_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
lean_ctor_set(v___x_1749_, 1, v___x_1747_);
return v___x_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4(lean_object* v_mvarId_1750_, lean_object* v_e_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
uint8_t v___x_1761_; 
v___x_1761_ = l_Lean_Expr_hasExprMVar(v_e_1751_);
if (v___x_1761_ == 0)
{
uint8_t v___x_1762_; uint8_t v_tag_1763_; lean_object* v___x_1764_; 
lean_dec_ref(v_e_1751_);
v___x_1762_ = 1;
v_tag_1763_ = 0;
v___x_1764_ = lean_box(v___x_1762_);
struct lean_results_1 _res = {v___x_1764_, v_tag_1763_};
return _res;
}
else
{
uint8_t v___x_1765_; lean_object* v___x_1766_; lean_object* v___y_1767_; uint8_t v___y_1768_; 
v___x_1765_ = 0;
v___x_1766_ = lean_obj_once(&l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__1, &l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__1_once, _init_l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___closed__1);
{
struct lean_results_1 _res = l___private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6(v_mvarId_1750_, v_e_1751_, v___x_1766_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_);
v___y_1767_ = _res.v0;
v___y_1768_ = _res.v1;
}
if (v___y_1768_ == 0)
{
lean_object* v_fst_1769_; 
v_fst_1769_ = lean_ctor_get(v___y_1767_, 0);
lean_inc(v_fst_1769_);
lean_dec(v___y_1767_);
if (lean_obj_tag(v_fst_1769_) == 0)
{
uint8_t v_tag_1770_; lean_object* v___x_1771_; 
lean_dec_ref_known(v_fst_1769_, 1);
v_tag_1770_ = 0;
v___x_1771_ = lean_box(v___x_1765_);
struct lean_results_1 _res = {v___x_1771_, v_tag_1770_};
return _res;
}
else
{
uint8_t v_tag_1772_; lean_object* v___x_1773_; 
lean_dec_ref_known(v_fst_1769_, 1);
v_tag_1772_ = 0;
v___x_1773_ = lean_box(v___x_1761_);
struct lean_results_1 _res = {v___x_1773_, v_tag_1772_};
return _res;
}
}
else
{
uint8_t v_tag_1774_; 
v_tag_1774_ = 1;
struct lean_results_1 _res = {v___y_1767_, v_tag_1774_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4___boxed(lean_object* v_mvarId_1775_, lean_object* v_e_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v_res_1786_; 
{
struct lean_results_1 _res = l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4(v_mvarId_1775_, v_e_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
v_res_1786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1786_, 0, _res.v0);
}
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v_mvarId_1775_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11_spec__13___redArg(lean_object* v_x_1787_, lean_object* v_x_1788_, lean_object* v_x_1789_, lean_object* v_x_1790_){
_start:
{
lean_object* v_ks_1791_; lean_object* v_vs_1792_; lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1816_; 
v_ks_1791_ = lean_ctor_get(v_x_1787_, 0);
v_vs_1792_ = lean_ctor_get(v_x_1787_, 1);
v_isSharedCheck_1816_ = !lean_is_exclusive(v_x_1787_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1794_ = v_x_1787_;
v_isShared_1795_ = v_isSharedCheck_1816_;
goto v_resetjp_1793_;
}
else
{
lean_inc(v_vs_1792_);
lean_inc(v_ks_1791_);
lean_dec(v_x_1787_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1816_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
lean_object* v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = lean_array_get_size(v_ks_1791_);
v___x_1797_ = lean_nat_dec_lt(v_x_1788_, v___x_1796_);
if (v___x_1797_ == 0)
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1801_; 
lean_dec(v_x_1788_);
v___x_1798_ = lean_array_push(v_ks_1791_, v_x_1789_);
v___x_1799_ = lean_array_push(v_vs_1792_, v_x_1790_);
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 1, v___x_1799_);
lean_ctor_set(v___x_1794_, 0, v___x_1798_);
v___x_1801_ = v___x_1794_;
goto v_reusejp_1800_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v___x_1798_);
lean_ctor_set(v_reuseFailAlloc_1802_, 1, v___x_1799_);
v___x_1801_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1800_;
}
v_reusejp_1800_:
{
return v___x_1801_;
}
}
else
{
lean_object* v_k_x27_1803_; uint8_t v___x_1804_; 
v_k_x27_1803_ = lean_array_fget_borrowed(v_ks_1791_, v_x_1788_);
v___x_1804_ = l_Lean_instBEqMVarId_beq(v_x_1789_, v_k_x27_1803_);
if (v___x_1804_ == 0)
{
lean_object* v___x_1806_; 
if (v_isShared_1795_ == 0)
{
v___x_1806_ = v___x_1794_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_ks_1791_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v_vs_1792_);
v___x_1806_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1807_ = lean_unsigned_to_nat(1u);
v___x_1808_ = lean_nat_add(v_x_1788_, v___x_1807_);
lean_dec(v_x_1788_);
v_x_1787_ = v___x_1806_;
v_x_1788_ = v___x_1808_;
goto _start;
}
}
else
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1814_; 
v___x_1811_ = lean_array_fset(v_ks_1791_, v_x_1788_, v_x_1789_);
v___x_1812_ = lean_array_fset(v_vs_1792_, v_x_1788_, v_x_1790_);
lean_dec(v_x_1788_);
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 1, v___x_1812_);
lean_ctor_set(v___x_1794_, 0, v___x_1811_);
v___x_1814_ = v___x_1794_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v___x_1811_);
lean_ctor_set(v_reuseFailAlloc_1815_, 1, v___x_1812_);
v___x_1814_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
return v___x_1814_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11___redArg(lean_object* v_n_1817_, lean_object* v_k_1818_, lean_object* v_v_1819_){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = lean_unsigned_to_nat(0u);
v___x_1821_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11_spec__13___redArg(v_n_1817_, v___x_1820_, v_k_1818_, v_v_1819_);
return v___x_1821_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(lean_object* v_x_1823_, size_t v_x_1824_, size_t v_x_1825_, lean_object* v_x_1826_, lean_object* v_x_1827_){
_start:
{
if (lean_ptr_tag(v_x_1823_) == 0)
{
lean_object* v_es_1828_; size_t v___x_1829_; size_t v___x_1830_; lean_object* v_j_1831_; lean_object* v___x_1832_; uint8_t v___x_1833_; 
v_es_1828_ = lean_ctor_get(v_x_1823_, 0);
v___x_1829_ = ((size_t)31ULL);
v___x_1830_ = lean_usize_land(v_x_1824_, v___x_1829_);
v_j_1831_ = lean_usize_to_nat(v___x_1830_);
v___x_1832_ = lean_array_get_size(v_es_1828_);
v___x_1833_ = lean_nat_dec_lt(v_j_1831_, v___x_1832_);
if (v___x_1833_ == 0)
{
lean_dec(v_j_1831_);
lean_dec(v_x_1827_);
lean_dec(v_x_1826_);
return v_x_1823_;
}
else
{
lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1873_; 
lean_inc_ref(v_es_1828_);
v_isSharedCheck_1873_ = !lean_is_exclusive(v_x_1823_);
if (v_isSharedCheck_1873_ == 0)
{
lean_object* v_unused_1874_; 
v_unused_1874_ = lean_ctor_get(v_x_1823_, 0);
lean_dec(v_unused_1874_);
v___x_1835_ = v_x_1823_;
v_isShared_1836_ = v_isSharedCheck_1873_;
goto v_resetjp_1834_;
}
else
{
lean_dec(v_x_1823_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1873_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v_xs_1837_; lean_object* v_v_1838_; lean_object* v___x_1839_; lean_object* v_xs_x27_1840_; lean_object* v___y_1842_; 
v_xs_1837_ = lean_ensure_exclusive_array(v_es_1828_);
v_v_1838_ = lean_array_fget_borrowed(v_xs_1837_, v_j_1831_);
v___x_1839_ = lean_box(0);
v_xs_x27_1840_ = lean_array_fset_exclusive_no_dec(v_xs_1837_, v_j_1831_, v___x_1839_);
switch(lean_obj_tag(v_v_1838_))
{
case 0:
{
lean_object* v_key_1847_; lean_object* v_val_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1858_; 
v_key_1847_ = lean_ctor_get(v_v_1838_, 0);
v_val_1848_ = lean_ctor_get(v_v_1838_, 1);
v_isSharedCheck_1858_ = !lean_is_exclusive(v_v_1838_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1850_ = v_v_1838_;
v_isShared_1851_ = v_isSharedCheck_1858_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_val_1848_);
lean_inc(v_key_1847_);
lean_dec(v_v_1838_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1858_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
uint8_t v___x_1852_; 
v___x_1852_ = l_Lean_instBEqMVarId_beq(v_x_1826_, v_key_1847_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
lean_del_object(v___x_1850_);
v___x_1853_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1847_, v_val_1848_, v_x_1826_, v_x_1827_);
v___x_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1853_);
v___y_1842_ = v___x_1854_;
goto v___jp_1841_;
}
else
{
lean_object* v___x_1856_; 
lean_dec(v_val_1848_);
lean_dec(v_key_1847_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 1, v_x_1827_);
lean_ctor_set(v___x_1850_, 0, v_x_1826_);
v___x_1856_ = v___x_1850_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_x_1826_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v_x_1827_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
v___y_1842_ = v___x_1856_;
goto v___jp_1841_;
}
}
}
}
case 1:
{
lean_object* v_node_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1871_; 
v_node_1859_ = lean_ctor_get(v_v_1838_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v_v_1838_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1861_ = v_v_1838_;
v_isShared_1862_ = v_isSharedCheck_1871_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_node_1859_);
lean_dec(v_v_1838_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1871_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
size_t v___x_1863_; size_t v___x_1864_; size_t v___x_1865_; size_t v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1869_; 
v___x_1863_ = ((size_t)5ULL);
v___x_1864_ = lean_usize_shift_right(v_x_1824_, v___x_1863_);
v___x_1865_ = ((size_t)1ULL);
v___x_1866_ = lean_usize_add(v_x_1825_, v___x_1865_);
v___x_1867_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(v_node_1859_, v___x_1864_, v___x_1866_, v_x_1826_, v_x_1827_);
if (v_isShared_1862_ == 0)
{
lean_ctor_set(v___x_1861_, 0, v___x_1867_);
v___x_1869_ = v___x_1861_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___x_1867_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
v___y_1842_ = v___x_1869_;
goto v___jp_1841_;
}
}
}
case 2:
{
lean_object* v___x_1872_; 
v___x_1872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1872_, 0, v_x_1826_);
lean_ctor_set(v___x_1872_, 1, v_x_1827_);
v___y_1842_ = v___x_1872_;
goto v___jp_1841_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1841_:
{
lean_object* v___x_1843_; lean_object* v___x_1845_; 
v___x_1843_ = lean_array_fset(v_xs_x27_1840_, v_j_1831_, v___y_1842_);
lean_dec(v_j_1831_);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 0, v___x_1843_);
v___x_1845_ = v___x_1835_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v___x_1843_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
return v___x_1845_;
}
}
}
}
}
else
{
lean_object* v_ks_1875_; lean_object* v_vs_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1894_; 
v_ks_1875_ = lean_ctor_get(v_x_1823_, 0);
v_vs_1876_ = lean_ctor_get(v_x_1823_, 1);
v_isSharedCheck_1894_ = !lean_is_exclusive(v_x_1823_);
if (v_isSharedCheck_1894_ == 0)
{
v___x_1878_ = v_x_1823_;
v_isShared_1879_ = v_isSharedCheck_1894_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_vs_1876_);
lean_inc(v_ks_1875_);
lean_dec(v_x_1823_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1894_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1881_; 
if (v_isShared_1879_ == 0)
{
v___x_1881_ = v___x_1878_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_ks_1875_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v_vs_1876_);
v___x_1881_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
lean_object* v_newNode_1882_; size_t v___x_1883_; uint8_t v___x_1884_; 
v_newNode_1882_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11___redArg(v___x_1881_, v_x_1826_, v_x_1827_);
v___x_1883_ = ((size_t)7ULL);
v___x_1884_ = lean_usize_dec_le(v___x_1883_, v_x_1825_);
if (v___x_1884_ == 0)
{
lean_object* v___x_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1885_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1882_);
v___x_1886_ = lean_unsigned_to_nat(4u);
v___x_1887_ = lean_nat_dec_lt(v___x_1885_, v___x_1886_);
lean_dec(v___x_1885_);
if (v___x_1887_ == 0)
{
lean_object* v_ks_1888_; lean_object* v_vs_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
v_ks_1888_ = lean_ctor_get(v_newNode_1882_, 0);
lean_inc_ref(v_ks_1888_);
v_vs_1889_ = lean_ctor_get(v_newNode_1882_, 1);
lean_inc_ref(v_vs_1889_);
lean_dec_ref(v_newNode_1882_);
v___x_1890_ = lean_unsigned_to_nat(0u);
v___x_1891_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___closed__0);
v___x_1892_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg(v_x_1825_, v_ks_1888_, v_vs_1889_, v___x_1890_, v___x_1891_);
lean_dec_ref(v_vs_1889_);
lean_dec_ref(v_ks_1888_);
return v___x_1892_;
}
else
{
return v_newNode_1882_;
}
}
else
{
return v_newNode_1882_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg(size_t v_depth_1895_, lean_object* v_keys_1896_, lean_object* v_vals_1897_, lean_object* v_i_1898_, lean_object* v_entries_1899_){
_start:
{
lean_object* v___x_1900_; uint8_t v___x_1901_; 
v___x_1900_ = lean_array_get_size(v_keys_1896_);
v___x_1901_ = lean_nat_dec_lt(v_i_1898_, v___x_1900_);
if (v___x_1901_ == 0)
{
lean_dec(v_i_1898_);
return v_entries_1899_;
}
else
{
lean_object* v_k_1902_; lean_object* v_v_1903_; uint64_t v___x_1904_; size_t v_h_1905_; size_t v___x_1906_; lean_object* v___x_1907_; size_t v___x_1908_; size_t v___x_1909_; size_t v___x_1910_; size_t v_h_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v_k_1902_ = lean_array_fget_borrowed(v_keys_1896_, v_i_1898_);
v_v_1903_ = lean_array_fget_borrowed(v_vals_1897_, v_i_1898_);
v___x_1904_ = l_Lean_instHashableMVarId_hash(v_k_1902_);
v_h_1905_ = lean_uint64_to_usize(v___x_1904_);
v___x_1906_ = ((size_t)5ULL);
v___x_1907_ = lean_unsigned_to_nat(1u);
v___x_1908_ = ((size_t)1ULL);
v___x_1909_ = lean_usize_sub(v_depth_1895_, v___x_1908_);
v___x_1910_ = lean_usize_mul(v___x_1906_, v___x_1909_);
v_h_1911_ = lean_usize_shift_right(v_h_1905_, v___x_1910_);
v___x_1912_ = lean_nat_add(v_i_1898_, v___x_1907_);
lean_dec(v_i_1898_);
lean_inc(v_v_1903_);
lean_inc(v_k_1902_);
v___x_1913_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(v_entries_1899_, v_h_1911_, v_depth_1895_, v_k_1902_, v_v_1903_);
v_i_1898_ = v___x_1912_;
v_entries_1899_ = v___x_1913_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg___boxed(lean_object* v_depth_1915_, lean_object* v_keys_1916_, lean_object* v_vals_1917_, lean_object* v_i_1918_, lean_object* v_entries_1919_){
_start:
{
size_t v_depth_boxed_1920_; lean_object* v_res_1921_; 
v_depth_boxed_1920_ = lean_unbox_usize(v_depth_1915_);
lean_dec(v_depth_1915_);
v_res_1921_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg(v_depth_boxed_1920_, v_keys_1916_, v_vals_1917_, v_i_1918_, v_entries_1919_);
lean_dec_ref(v_vals_1917_);
lean_dec_ref(v_keys_1916_);
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg___boxed(lean_object* v_x_1922_, lean_object* v_x_1923_, lean_object* v_x_1924_, lean_object* v_x_1925_, lean_object* v_x_1926_){
_start:
{
size_t v_x_85735__boxed_1927_; size_t v_x_85736__boxed_1928_; lean_object* v_res_1929_; 
v_x_85735__boxed_1927_ = lean_unbox_usize(v_x_1923_);
lean_dec(v_x_1923_);
v_x_85736__boxed_1928_ = lean_unbox_usize(v_x_1924_);
lean_dec(v_x_1924_);
v_res_1929_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(v_x_1922_, v_x_85735__boxed_1927_, v_x_85736__boxed_1928_, v_x_1925_, v_x_1926_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1___redArg(lean_object* v_x_1930_, lean_object* v_x_1931_, lean_object* v_x_1932_){
_start:
{
uint64_t v___x_1933_; size_t v___x_1934_; size_t v___x_1935_; lean_object* v___x_1936_; 
v___x_1933_ = l_Lean_instHashableMVarId_hash(v_x_1931_);
v___x_1934_ = lean_uint64_to_usize(v___x_1933_);
v___x_1935_ = ((size_t)1ULL);
v___x_1936_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(v_x_1930_, v___x_1934_, v___x_1935_, v_x_1931_, v_x_1932_);
return v___x_1936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg(lean_object* v_mvarId_1937_, lean_object* v_val_1938_, lean_object* v___y_1939_){
_start:
{
lean_object* v___x_1941_; lean_object* v_mctx_1942_; lean_object* v_cache_1943_; lean_object* v_zetaDeltaFVarIds_1944_; lean_object* v_postponed_1945_; lean_object* v_diag_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1975_; 
v___x_1941_ = lean_st_ref_take(v___y_1939_);
v_mctx_1942_ = lean_ctor_get(v___x_1941_, 0);
v_cache_1943_ = lean_ctor_get(v___x_1941_, 1);
v_zetaDeltaFVarIds_1944_ = lean_ctor_get(v___x_1941_, 2);
v_postponed_1945_ = lean_ctor_get(v___x_1941_, 3);
v_diag_1946_ = lean_ctor_get(v___x_1941_, 4);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1948_ = v___x_1941_;
v_isShared_1949_ = v_isSharedCheck_1975_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_diag_1946_);
lean_inc(v_postponed_1945_);
lean_inc(v_zetaDeltaFVarIds_1944_);
lean_inc(v_cache_1943_);
lean_inc(v_mctx_1942_);
lean_dec(v___x_1941_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1975_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v_depth_1950_; lean_object* v_levelAssignDepth_1951_; lean_object* v_lmvarCounter_1952_; lean_object* v_mvarCounter_1953_; lean_object* v_lDecls_1954_; lean_object* v_decls_1955_; lean_object* v_userNames_1956_; lean_object* v_lAssignment_1957_; lean_object* v_eAssignment_1958_; lean_object* v_dAssignment_1959_; lean_object* v_instanceTypedMVars_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1974_; 
v_depth_1950_ = lean_ctor_get(v_mctx_1942_, 0);
v_levelAssignDepth_1951_ = lean_ctor_get(v_mctx_1942_, 1);
v_lmvarCounter_1952_ = lean_ctor_get(v_mctx_1942_, 2);
v_mvarCounter_1953_ = lean_ctor_get(v_mctx_1942_, 3);
v_lDecls_1954_ = lean_ctor_get(v_mctx_1942_, 4);
v_decls_1955_ = lean_ctor_get(v_mctx_1942_, 5);
v_userNames_1956_ = lean_ctor_get(v_mctx_1942_, 6);
v_lAssignment_1957_ = lean_ctor_get(v_mctx_1942_, 7);
v_eAssignment_1958_ = lean_ctor_get(v_mctx_1942_, 8);
v_dAssignment_1959_ = lean_ctor_get(v_mctx_1942_, 9);
v_instanceTypedMVars_1960_ = lean_ctor_get(v_mctx_1942_, 10);
v_isSharedCheck_1974_ = !lean_is_exclusive(v_mctx_1942_);
if (v_isSharedCheck_1974_ == 0)
{
v___x_1962_ = v_mctx_1942_;
v_isShared_1963_ = v_isSharedCheck_1974_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_instanceTypedMVars_1960_);
lean_inc(v_dAssignment_1959_);
lean_inc(v_eAssignment_1958_);
lean_inc(v_lAssignment_1957_);
lean_inc(v_userNames_1956_);
lean_inc(v_decls_1955_);
lean_inc(v_lDecls_1954_);
lean_inc(v_mvarCounter_1953_);
lean_inc(v_lmvarCounter_1952_);
lean_inc(v_levelAssignDepth_1951_);
lean_inc(v_depth_1950_);
lean_dec(v_mctx_1942_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1974_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1967_; 
v___x_1964_ = lean_box(0);
v___x_1965_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1___redArg(v_eAssignment_1958_, v_mvarId_1937_, v_val_1938_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 8, v___x_1965_);
v___x_1967_ = v___x_1962_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v_depth_1950_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v_levelAssignDepth_1951_);
lean_ctor_set(v_reuseFailAlloc_1973_, 2, v_lmvarCounter_1952_);
lean_ctor_set(v_reuseFailAlloc_1973_, 3, v_mvarCounter_1953_);
lean_ctor_set(v_reuseFailAlloc_1973_, 4, v_lDecls_1954_);
lean_ctor_set(v_reuseFailAlloc_1973_, 5, v_decls_1955_);
lean_ctor_set(v_reuseFailAlloc_1973_, 6, v_userNames_1956_);
lean_ctor_set(v_reuseFailAlloc_1973_, 7, v_lAssignment_1957_);
lean_ctor_set(v_reuseFailAlloc_1973_, 8, v___x_1965_);
lean_ctor_set(v_reuseFailAlloc_1973_, 9, v_dAssignment_1959_);
lean_ctor_set(v_reuseFailAlloc_1973_, 10, v_instanceTypedMVars_1960_);
v___x_1967_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
lean_object* v___x_1969_; 
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 0, v___x_1967_);
v___x_1969_ = v___x_1948_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1972_; 
v_reuseFailAlloc_1972_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1972_, 0, v___x_1967_);
lean_ctor_set(v_reuseFailAlloc_1972_, 1, v_cache_1943_);
lean_ctor_set(v_reuseFailAlloc_1972_, 2, v_zetaDeltaFVarIds_1944_);
lean_ctor_set(v_reuseFailAlloc_1972_, 3, v_postponed_1945_);
lean_ctor_set(v_reuseFailAlloc_1972_, 4, v_diag_1946_);
v___x_1969_ = v_reuseFailAlloc_1972_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
lean_object* v___x_1970_; uint8_t v_tag_1971_; 
v___x_1970_ = lean_st_ref_put(v___y_1939_, v___x_1969_);
v_tag_1971_ = 0;
struct lean_results_1 _res = {v___x_1964_, v_tag_1971_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg___boxed(lean_object* v_mvarId_1976_, lean_object* v_val_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v_res_1980_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg(v_mvarId_1976_, v_val_1977_, v___y_1978_);
v_res_1980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1980_, 0, _res.v0);
}
lean_dec(v___y_1978_);
return v_res_1980_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; 
v___x_1981_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1982_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1981_);
return v___x_1982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg(lean_object* v_o_1983_, lean_object* v___y_1984_){
_start:
{
lean_object* v___x_1986_; lean_object* v_env_1987_; lean_object* v___x_1988_; lean_object* v_toEnvExtension_1989_; lean_object* v_asyncMode_1990_; lean_object* v___x_1991_; uint8_t v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v_state_1995_; lean_object* v_merged_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2004_; 
v___x_1986_ = lean_st_ref_get(v___y_1984_);
v_env_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc_ref(v_env_1987_);
lean_dec(v___x_1986_);
v___x_1988_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1989_ = lean_ctor_get(v___x_1988_, 0);
v_asyncMode_1990_ = lean_ctor_get(v_toEnvExtension_1989_, 2);
v___x_1991_ = lean_box(0);
v___x_1992_ = 0;
v___x_1993_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___closed__0);
v___x_1994_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1993_, v_toEnvExtension_1989_, v_env_1987_, v_asyncMode_1990_, v___x_1991_, v___x_1992_);
lean_dec_ref(v_env_1987_);
v_state_1995_ = lean_ctor_get(v___x_1994_, 1);
lean_inc(v_state_1995_);
lean_dec(v___x_1994_);
v_merged_1996_ = lean_ctor_get(v_state_1995_, 0);
v_isSharedCheck_2004_ = !lean_is_exclusive(v_state_1995_);
if (v_isSharedCheck_2004_ == 0)
{
lean_object* v_unused_2005_; 
v_unused_2005_ = lean_ctor_get(v_state_1995_, 1);
lean_dec(v_unused_2005_);
v___x_1998_ = v_state_1995_;
v_isShared_1999_ = v_isSharedCheck_2004_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_merged_1996_);
lean_dec(v_state_1995_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2004_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 1, v_merged_1996_);
lean_ctor_set(v___x_1998_, 0, v_o_1983_);
v___x_2001_ = v___x_1998_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v_o_1983_);
lean_ctor_set(v_reuseFailAlloc_2003_, 1, v_merged_1996_);
v___x_2001_ = v_reuseFailAlloc_2003_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
uint8_t v_tag_2002_; 
v_tag_2002_ = 0;
struct lean_results_1 _res = {v___x_2001_, v_tag_2002_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg___boxed(lean_object* v_o_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
lean_object* v_res_2009_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg(v_o_2006_, v___y_2007_);
v_res_2009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2009_, 0, _res.v0);
}
lean_dec(v___y_2007_);
return v_res_2009_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2(lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_){
_start:
{
lean_object* v___x_2019_; 
v___x_2019_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2016_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg(v___x_2019_, v___y_2017_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2___boxed(lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v_res_2031_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2(v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_);
v_res_2031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2031_, 0, _res.v0);
}
lean_dec(v___y_2029_);
lean_dec_ref(v___y_2028_);
lean_dec(v___y_2027_);
lean_dec_ref(v___y_2026_);
lean_dec(v___y_2025_);
lean_dec_ref(v___y_2024_);
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
return v_res_2031_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__6(void){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2039_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__5));
v___x_2040_ = l_Lean_stringToMessageData(v___x_2039_);
return v___x_2040_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__8(void){
_start:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2042_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__7));
v___x_2043_ = l_Lean_stringToMessageData(v___x_2042_);
return v___x_2043_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5(lean_object* v_usingArg_2047_, lean_object* v_snd_2048_, uint8_t v___x_2049_, lean_object* v___x_2050_, uint8_t v___x_2051_, uint8_t v_useReducible_2052_, uint8_t v___x_2053_, lean_object* v___x_2054_, lean_object* v___x_2055_, lean_object* v_simprocs_2056_, lean_object* v_discharge_x3f_2057_, lean_object* v_snd_2058_, lean_object* v___f_2059_, lean_object* v___x_2060_, lean_object* v___x_2061_, lean_object* v___x_2062_, lean_object* v___x_2063_, lean_object* v___f_2064_, lean_object* v_a_2065_, lean_object* v___x_2066_, lean_object* v___f_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___y_2095_; lean_object* v___y_2096_; lean_object* v___y_2097_; lean_object* v___y_2098_; lean_object* v___y_2099_; lean_object* v___y_2100_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2123_; lean_object* v___y_2124_; lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2127_; 
if (lean_obj_tag(v_usingArg_2047_) == 1)
{
lean_object* v_val_2205_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___x_2237_; lean_object* v_infoState_2238_; uint8_t v_enabled_2239_; 
v_val_2205_ = lean_ctor_get(v_usingArg_2047_, 0);
lean_inc(v_val_2205_);
lean_dec_ref_known(v_usingArg_2047_, 1);
v___x_2237_ = lean_st_ref_get(v___y_2075_);
v_infoState_2238_ = lean_ctor_get(v___x_2237_, 8);
lean_inc_ref(v_infoState_2238_);
lean_dec(v___x_2237_);
v_enabled_2239_ = lean_ctor_get_uint8(v_infoState_2238_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2238_);
if (v_enabled_2239_ == 0)
{
lean_dec_ref(v___f_2067_);
v___y_2207_ = v___y_2068_;
v___y_2208_ = v___y_2069_;
v___y_2209_ = v___y_2070_;
v___y_2210_ = v___y_2071_;
v___y_2211_ = v___y_2072_;
v___y_2212_ = v___y_2073_;
v___y_2213_ = v___y_2074_;
v___y_2214_ = v___y_2075_;
goto v___jp_2206_;
}
else
{
lean_object* v___y_2240_; uint8_t v___y_2241_; lean_object* v___f_2242_; lean_object* v___y_2243_; uint8_t v___y_2244_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__6___redArg(v___y_2075_);
v___y_2240_ = _res.v0;
v___y_2241_ = _res.v1;
}
v___f_2242_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__4___boxed), 10, 1);
lean_closure_set(v___f_2242_, 0, v___y_2240_);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg(v___f_2242_, v___f_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2243_ = _res.v0;
v___y_2244_ = _res.v1;
}
if (v___y_2244_ == 0)
{
lean_dec(v___y_2243_);
v___y_2207_ = v___y_2068_;
v___y_2208_ = v___y_2069_;
v___y_2209_ = v___y_2070_;
v___y_2210_ = v___y_2071_;
v___y_2211_ = v___y_2072_;
v___y_2212_ = v___y_2073_;
v___y_2213_ = v___y_2074_;
v___y_2214_ = v___y_2075_;
goto v___jp_2206_;
}
else
{
uint8_t v_tag_2245_; 
lean_dec(v_val_2205_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2245_ = 1;
struct lean_results_1 _res = {v___y_2243_, v_tag_2245_};
return _res;
}
}
v___jp_2206_:
{
lean_object* v___x_2215_; lean_object* v_mctx_2216_; lean_object* v_mvarCounter_2217_; lean_object* v___x_2218_; lean_object* v___y_2219_; uint8_t v___y_2220_; 
v___x_2215_ = lean_st_ref_get(v___y_2212_);
v_mctx_2216_ = lean_ctor_get(v___x_2215_, 0);
lean_inc_ref(v_mctx_2216_);
lean_dec(v___x_2215_);
v_mvarCounter_2217_ = lean_ctor_get(v_mctx_2216_, 3);
lean_inc(v_mvarCounter_2217_);
lean_dec_ref(v_mctx_2216_);
v___x_2218_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTerm(v_val_2205_, v___x_2218_, v___x_2049_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
v___y_2219_ = _res.v0;
v___y_2220_ = _res.v1;
}
if (v___y_2220_ == 0)
{
lean_object* v___y_2221_; uint8_t v___y_2222_; 
lean_inc(v___y_2219_);
{
struct lean_results_1 _res = l_Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4(v_snd_2048_, v___y_2219_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
v___y_2221_ = _res.v0;
v___y_2222_ = _res.v1;
}
if (v___y_2222_ == 0)
{
uint8_t v___x_2223_; 
v___x_2223_ = lean_unbox(v___y_2221_);
lean_dec(v___y_2221_);
if (v___x_2223_ == 0)
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___y_2232_; uint8_t v___y_2233_; uint8_t v_tag_2234_; 
lean_dec(v_mvarCounter_2217_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
v___x_2224_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__6, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__6_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__6);
v___x_2225_ = l_Lean_indentExpr(v___y_2219_);
v___x_2226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2224_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
v___x_2227_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__8, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__8_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__8);
v___x_2228_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2226_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
v___x_2229_ = l_Lean_Expr_mvar___override(v_snd_2048_);
v___x_2230_ = l_Lean_MessageData_ofExpr(v___x_2229_);
v___x_2231_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2228_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg(v___x_2231_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
v_tag_2234_ = 1;
struct lean_results_1 _res = {v___y_2232_, v_tag_2234_};
return _res;
}
else
{
v___y_2116_ = v___y_2219_;
v___y_2117_ = v___x_2218_;
v___y_2118_ = v_mvarCounter_2217_;
v___y_2119_ = v___x_2218_;
v___y_2120_ = v___y_2207_;
v___y_2121_ = v___y_2208_;
v___y_2122_ = v___y_2209_;
v___y_2123_ = v___y_2210_;
v___y_2124_ = v___y_2211_;
v___y_2125_ = v___y_2212_;
v___y_2126_ = v___y_2213_;
v___y_2127_ = v___y_2214_;
goto v___jp_2115_;
}
}
else
{
uint8_t v_tag_2235_; 
lean_dec(v___y_2219_);
lean_dec(v_mvarCounter_2217_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2235_ = 1;
struct lean_results_1 _res = {v___y_2221_, v_tag_2235_};
return _res;
}
}
else
{
uint8_t v_tag_2236_; 
lean_dec(v_mvarCounter_2217_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2236_ = 1;
struct lean_results_1 _res = {v___y_2219_, v_tag_2236_};
return _res;
}
}
}
else
{
lean_object* v_lctx_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
lean_dec_ref(v___f_2067_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v___x_2050_);
lean_dec(v_usingArg_2047_);
v_lctx_2246_ = lean_ctor_get(v___y_2072_, 2);
v___x_2247_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__10));
v___x_2248_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2246_, v___x_2247_);
if (lean_obj_tag(v___x_2248_) == 1)
{
lean_object* v_val_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___y_2253_; uint8_t v___y_2254_; 
v_val_2249_ = lean_ctor_get(v___x_2248_, 0);
lean_inc(v_val_2249_);
lean_dec_ref_known(v___x_2248_, 1);
v___x_2250_ = l_Lean_LocalDecl_fvarId(v_val_2249_);
lean_dec(v_val_2249_);
v___x_2251_ = lean_mk_empty_array_with_capacity(v___x_2054_);
v___x_2252_ = lean_array_push(v___x_2251_, v___x_2250_);
lean_inc_ref(v_snd_2058_);
{
struct lean_results_1 _res = l_Lean_Meta_simpGoal(v_snd_2048_, v___x_2055_, v_simprocs_2056_, v_discharge_x3f_2057_, v___x_2051_, v___x_2252_, v_snd_2058_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2253_ = _res.v0;
v___y_2254_ = _res.v1;
}
if (v___y_2254_ == 0)
{
lean_object* v_fst_2255_; 
v_fst_2255_ = lean_ctor_get(v___y_2253_, 0);
if (lean_obj_tag(v_fst_2255_) == 1)
{
lean_object* v_val_2256_; lean_object* v_snd_2257_; lean_object* v_snd_2258_; lean_object* v___y_2259_; uint8_t v___y_2260_; 
lean_dec_ref(v_snd_2058_);
v_val_2256_ = lean_ctor_get(v_fst_2255_, 0);
lean_inc(v_val_2256_);
v_snd_2257_ = lean_ctor_get(v___y_2253_, 1);
lean_inc(v_snd_2257_);
lean_dec(v___y_2253_);
v_snd_2258_ = lean_ctor_get(v_val_2256_, 1);
lean_inc(v_snd_2258_);
lean_dec(v_val_2256_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_snd_2258_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
if (v___y_2260_ == 0)
{
uint8_t v_tag_2261_; 
lean_dec(v___y_2259_);
v_tag_2261_ = 0;
struct lean_results_1 _res = {v_snd_2257_, v_tag_2261_};
return _res;
}
else
{
uint8_t v_tag_2262_; 
lean_dec(v_snd_2257_);
v_tag_2262_ = 1;
struct lean_results_1 _res = {v___y_2259_, v_tag_2262_};
return _res;
}
}
else
{
uint8_t v_tag_2263_; 
lean_dec(v___y_2253_);
v_tag_2263_ = 0;
struct lean_results_1 _res = {v_snd_2058_, v_tag_2263_};
return _res;
}
}
else
{
uint8_t v_tag_2264_; 
lean_dec_ref(v_snd_2058_);
v_tag_2264_ = 1;
struct lean_results_1 _res = {v___y_2253_, v_tag_2264_};
return _res;
}
}
else
{
lean_object* v___y_2265_; uint8_t v___y_2266_; 
lean_dec(v___x_2248_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_snd_2048_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2265_ = _res.v0;
v___y_2266_ = _res.v1;
}
if (v___y_2266_ == 0)
{
uint8_t v_tag_2267_; 
lean_dec(v___y_2265_);
v_tag_2267_ = 0;
struct lean_results_1 _res = {v_snd_2058_, v_tag_2267_};
return _res;
}
else
{
uint8_t v_tag_2268_; 
lean_dec_ref(v_snd_2058_);
v_tag_2268_ = 1;
struct lean_results_1 _res = {v___y_2265_, v_tag_2268_};
return _res;
}
}
}
v___jp_2077_:
{
lean_object* v___y_2081_; uint8_t v___y_2082_; uint8_t v_tag_2083_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg(v_snd_2048_, v___y_2079_, v___y_2080_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
lean_dec(v___y_2081_);
v_tag_2083_ = 0;
struct lean_results_1 _res = {v___y_2078_, v_tag_2083_};
return _res;
}
v___jp_2084_:
{
lean_object* v___y_2101_; uint8_t v___y_2102_; 
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___y_2095_, v___y_2094_, v___y_2088_);
v___y_2101_ = _res.v0;
v___y_2102_ = _res.v1;
}
if (v___y_2102_ == 0)
{
lean_object* v___y_2103_; uint8_t v___y_2104_; 
lean_inc(v___y_2101_);
{
struct lean_results_1 _res = l_Lean_MVarId_rename(v___y_2092_, v___y_2100_, v___y_2101_, v___y_2097_, v___y_2093_, v___y_2094_, v___y_2088_);
v___y_2103_ = _res.v0;
v___y_2104_ = _res.v1;
}
if (v___y_2104_ == 0)
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___f_2109_; lean_object* v___y_2110_; uint8_t v___y_2111_; 
v___x_2105_ = lean_box(v___x_2049_);
v___x_2106_ = lean_box(v___x_2051_);
v___x_2107_ = lean_box(v_useReducible_2052_);
v___x_2108_ = lean_box(v___x_2053_);
lean_inc(v___y_2103_);
v___f_2109_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__3___boxed), 19, 10);
lean_closure_set(v___f_2109_, 0, v___y_2103_);
lean_closure_set(v___f_2109_, 1, v___y_2101_);
lean_closure_set(v___f_2109_, 2, v___x_2105_);
lean_closure_set(v___f_2109_, 3, v___y_2085_);
lean_closure_set(v___f_2109_, 4, v___y_2087_);
lean_closure_set(v___f_2109_, 5, v___x_2050_);
lean_closure_set(v___f_2109_, 6, v___x_2106_);
lean_closure_set(v___f_2109_, 7, v___y_2086_);
lean_closure_set(v___f_2109_, 8, v___x_2107_);
lean_closure_set(v___f_2109_, 9, v___x_2108_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg(v___y_2103_, v___f_2109_, v___y_2089_, v___y_2096_, v___y_2098_, v___y_2090_, v___y_2097_, v___y_2093_, v___y_2094_, v___y_2088_);
v___y_2110_ = _res.v0;
v___y_2111_ = _res.v1;
}
if (v___y_2111_ == 0)
{
lean_dec(v___y_2110_);
v___y_2078_ = v___y_2091_;
v___y_2079_ = v___y_2099_;
v___y_2080_ = v___y_2093_;
goto v___jp_2077_;
}
else
{
uint8_t v_tag_2112_; 
lean_dec_ref(v___y_2099_);
lean_dec_ref(v___y_2091_);
lean_dec(v_snd_2048_);
v_tag_2112_ = 1;
struct lean_results_1 _res = {v___y_2110_, v_tag_2112_};
return _res;
}
}
else
{
uint8_t v_tag_2113_; 
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2099_);
lean_dec_ref(v___y_2091_);
lean_dec(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_2103_, v_tag_2113_};
return _res;
}
}
else
{
uint8_t v_tag_2114_; 
lean_dec(v___y_2100_);
lean_dec_ref(v___y_2099_);
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
lean_dec(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2114_ = 1;
struct lean_results_1 _res = {v___y_2101_, v_tag_2114_};
return _res;
}
}
v___jp_2115_:
{
lean_object* v___y_2128_; uint8_t v___y_2129_; 
lean_inc(v_snd_2048_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_snd_2048_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2128_ = _res.v0;
v___y_2129_ = _res.v1;
}
if (v___y_2129_ == 0)
{
lean_object* v___y_2130_; uint8_t v___y_2131_; 
lean_inc(v_snd_2048_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_snd_2048_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2130_ = _res.v0;
v___y_2131_ = _res.v1;
}
if (v___y_2131_ == 0)
{
lean_object* v___y_2132_; uint8_t v___y_2133_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2128_, v___y_2130_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2132_ = _res.v0;
v___y_2133_ = _res.v1;
}
if (v___y_2133_ == 0)
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___y_2136_; uint8_t v___y_2137_; 
v___x_2134_ = l_Lean_Expr_mvarId_x21(v___y_2132_);
v___x_2135_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__1));
lean_inc_ref(v___y_2116_);
{
struct lean_results_1 _res = l_Lean_MVarId_note(v___x_2134_, v___x_2135_, v___y_2116_, v___y_2119_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2136_ = _res.v0;
v___y_2137_ = _res.v1;
}
if (v___y_2137_ == 0)
{
lean_object* v_fst_2138_; lean_object* v_snd_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___y_2142_; uint8_t v___y_2143_; 
v_fst_2138_ = lean_ctor_get(v___y_2136_, 0);
lean_inc_n(v_fst_2138_, 2);
v_snd_2139_ = lean_ctor_get(v___y_2136_, 1);
lean_inc(v_snd_2139_);
lean_dec(v___y_2136_);
v___x_2140_ = lean_mk_empty_array_with_capacity(v___x_2054_);
v___x_2141_ = lean_array_push(v___x_2140_, v_fst_2138_);
{
struct lean_results_1 _res = l_Lean_Meta_simpGoal(v_snd_2139_, v___x_2055_, v_simprocs_2056_, v_discharge_x3f_2057_, v___x_2051_, v___x_2141_, v_snd_2058_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2142_ = _res.v0;
v___y_2143_ = _res.v1;
}
if (v___y_2143_ == 0)
{
lean_object* v_fst_2144_; 
v_fst_2144_ = lean_ctor_get(v___y_2142_, 0);
if (!lean_is_scalar(v_fst_2144_))
{
lean_object* v_val_2193_; lean_object* v_snd_2194_; lean_object* v_fst_2195_; lean_object* v_snd_2196_; lean_object* v___x_2197_; uint8_t v___x_2198_; 
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
v_val_2193_ = lean_ctor_get(v_fst_2144_, 0);
lean_inc(v_val_2193_);
v_snd_2194_ = lean_ctor_get(v___y_2142_, 1);
lean_inc(v_snd_2194_);
lean_dec(v___y_2142_);
v_fst_2195_ = lean_ctor_get(v_val_2193_, 0);
lean_inc(v_fst_2195_);
v_snd_2196_ = lean_ctor_get(v_val_2193_, 1);
lean_inc(v_snd_2196_);
lean_dec(v_val_2193_);
v___x_2197_ = lean_array_get_size(v_fst_2195_);
v___x_2198_ = lean_nat_dec_lt(v___x_2066_, v___x_2197_);
if (v___x_2198_ == 0)
{
lean_dec(v_fst_2195_);
v___y_2085_ = v___y_2116_;
v___y_2086_ = v___y_2117_;
v___y_2087_ = v___y_2118_;
v___y_2088_ = v___y_2127_;
v___y_2089_ = v___y_2120_;
v___y_2090_ = v___y_2123_;
v___y_2091_ = v_snd_2194_;
v___y_2092_ = v_snd_2196_;
v___y_2093_ = v___y_2125_;
v___y_2094_ = v___y_2126_;
v___y_2095_ = v___x_2135_;
v___y_2096_ = v___y_2121_;
v___y_2097_ = v___y_2124_;
v___y_2098_ = v___y_2122_;
v___y_2099_ = v___y_2132_;
v___y_2100_ = v_fst_2138_;
goto v___jp_2084_;
}
else
{
lean_object* v___x_2199_; 
lean_dec(v_fst_2138_);
v___x_2199_ = lean_array_fget(v_fst_2195_, v___x_2066_);
lean_dec(v_fst_2195_);
v___y_2085_ = v___y_2116_;
v___y_2086_ = v___y_2117_;
v___y_2087_ = v___y_2118_;
v___y_2088_ = v___y_2127_;
v___y_2089_ = v___y_2120_;
v___y_2090_ = v___y_2123_;
v___y_2091_ = v_snd_2194_;
v___y_2092_ = v_snd_2196_;
v___y_2093_ = v___y_2125_;
v___y_2094_ = v___y_2126_;
v___y_2095_ = v___x_2135_;
v___y_2096_ = v___y_2121_;
v___y_2097_ = v___y_2124_;
v___y_2098_ = v___y_2122_;
v___y_2099_ = v___y_2132_;
v___y_2100_ = v___x_2199_;
goto v___jp_2084_;
}
}
else
{
lean_object* v_snd_2145_; lean_object* v___x_2147_; uint8_t v_isShared_2148_; uint8_t v_isSharedCheck_2191_; 
lean_dec(v_fst_2138_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___x_2050_);
v_snd_2145_ = lean_ctor_get(v___y_2142_, 1);
v_isSharedCheck_2191_ = !lean_is_exclusive(v___y_2142_);
if (v_isSharedCheck_2191_ == 0)
{
lean_object* v_unused_2192_; 
v_unused_2192_ = lean_ctor_get(v___y_2142_, 0);
lean_dec(v_unused_2192_);
v___x_2147_ = v___y_2142_;
v_isShared_2148_ = v_isSharedCheck_2191_;
goto v_resetjp_2146_;
}
else
{
lean_inc(v_snd_2145_);
lean_dec(v___y_2142_);
v___x_2147_ = lean_box(0);
v_isShared_2148_ = v_isSharedCheck_2191_;
goto v_resetjp_2146_;
}
v_resetjp_2146_:
{
lean_object* v___y_2149_; uint8_t v___y_2150_; uint8_t v___x_2151_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2(v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2149_ = _res.v0;
v___y_2150_ = _res.v1;
}
v___x_2151_ = l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa(v___y_2149_);
lean_dec(v___y_2149_);
if (v___x_2151_ == 0)
{
lean_del_object(v___x_2147_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
v___y_2078_ = v_snd_2145_;
v___y_2079_ = v___y_2132_;
v___y_2080_ = v___y_2125_;
goto v___jp_2077_;
}
else
{
if (lean_ptr_tag(v___y_2116_) == 1)
{
lean_object* v_fvarId_2152_; lean_object* v_lctx_2153_; lean_object* v___x_2154_; 
v_fvarId_2152_ = lean_ctor_get(v___y_2116_, 0);
lean_inc(v_fvarId_2152_);
lean_dec_ref_known(v___y_2116_, 1);
v_lctx_2153_ = lean_ctor_get(v___y_2124_, 2);
v___x_2154_ = l_Lean_LocalContext_getRoundtrippingUserName_x3f(v_lctx_2153_, v_fvarId_2152_);
lean_dec(v_fvarId_2152_);
if (lean_obj_tag(v___x_2154_) == 1)
{
lean_object* v_val_2155_; lean_object* v___x_2157_; uint8_t v_isShared_2158_; uint8_t v_isSharedCheck_2190_; 
v_val_2155_ = lean_ctor_get(v___x_2154_, 0);
v_isSharedCheck_2190_ = !lean_is_exclusive(v___x_2154_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2157_ = v___x_2154_;
v_isShared_2158_ = v_isSharedCheck_2190_;
goto v_resetjp_2156_;
}
else
{
lean_inc(v_val_2155_);
lean_dec(v___x_2154_);
v___x_2157_ = lean_box(0);
v_isShared_2158_ = v_isSharedCheck_2190_;
goto v_resetjp_2156_;
}
v_resetjp_2156_:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = l_Lean_mkIdent(v_val_2155_);
lean_inc_ref(v___f_2059_);
lean_inc(v___y_2127_);
lean_inc_ref(v___y_2126_);
lean_inc(v___y_2125_);
lean_inc_ref(v___y_2124_);
lean_inc(v___y_2123_);
lean_inc_ref(v___y_2122_);
lean_inc(v___y_2121_);
lean_inc_ref(v___y_2120_);
v___x_2160_ = lean_apply_9(v___f_2059_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, lean_box(0));
if (lean_ptr_tag(v___x_2160_) == 0)
{
lean_object* v_a_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; 
v_a_2161_ = lean_ctor_get(v___x_2160_, 0);
lean_inc_n(v_a_2161_, 2);
lean_dec_ref_known(v___x_2160_, 1);
v___x_2162_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__2));
lean_inc_ref(v___x_2062_);
lean_inc_ref(v___x_2061_);
lean_inc_ref(v___x_2060_);
v___x_2163_ = l_Lean_Name_mkStr4(v___x_2060_, v___x_2061_, v___x_2062_, v___x_2162_);
v___x_2164_ = l_Lean_Syntax_node1(v_a_2161_, v___x_2063_, v___x_2159_);
v___x_2165_ = l_Lean_Syntax_node1(v_a_2161_, v___x_2163_, v___x_2164_);
lean_inc(v___y_2127_);
lean_inc_ref(v___y_2126_);
lean_inc(v___y_2125_);
lean_inc_ref(v___y_2124_);
lean_inc(v___y_2123_);
lean_inc_ref(v___y_2122_);
lean_inc(v___y_2121_);
lean_inc_ref(v___y_2120_);
v___x_2166_ = lean_apply_9(v___f_2059_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, lean_box(0));
if (lean_ptr_tag(v___x_2166_) == 0)
{
lean_object* v_a_2167_; lean_object* v_ref_2168_; lean_object* v___x_2169_; lean_object* v___x_2171_; 
v_a_2167_ = lean_ctor_get(v___x_2166_, 0);
lean_inc_n(v_a_2167_, 2);
lean_dec_ref_known(v___x_2166_, 1);
v_ref_2168_ = lean_ctor_get(v___y_2126_, 2);
v___x_2169_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__3));
if (v_isShared_2148_ == 0)
{
lean_ctor_set_tag(v___x_2147_, 2);
lean_ctor_set(v___x_2147_, 1, v___x_2169_);
lean_ctor_set(v___x_2147_, 0, v_a_2167_);
v___x_2171_ = v___x_2147_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v_a_2167_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v___x_2169_);
v___x_2171_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2176_; 
v___x_2172_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___closed__4));
v___x_2173_ = l_Lean_Name_mkStr4(v___x_2060_, v___x_2061_, v___x_2062_, v___x_2172_);
v___x_2174_ = l_Lean_Syntax_node2(v_a_2167_, v___x_2173_, v___x_2171_, v___x_2165_);
if (v_isShared_2158_ == 0)
{
lean_ctor_set(v___x_2157_, 0, v___x_2174_);
v___x_2176_ = v___x_2157_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2184_; 
v_reuseFailAlloc_2184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2184_, 0, v___x_2174_);
v___x_2176_ = v_reuseFailAlloc_2184_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
lean_object* v___x_2177_; 
lean_inc(v___y_2127_);
lean_inc_ref(v___y_2126_);
lean_inc(v___y_2125_);
lean_inc_ref(v___y_2124_);
lean_inc(v___y_2123_);
lean_inc_ref(v___y_2122_);
lean_inc(v___y_2121_);
lean_inc_ref(v___y_2120_);
v___x_2177_ = lean_apply_10(v___f_2064_, v___x_2176_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, lean_box(0));
if (lean_ptr_tag(v___x_2177_) == 0)
{
lean_object* v_a_2178_; lean_object* v___y_2179_; uint8_t v___y_2180_; 
v_a_2178_ = lean_ctor_get(v___x_2177_, 0);
lean_inc(v_a_2178_);
lean_dec_ref_known(v___x_2177_, 1);
lean_inc(v_ref_2168_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa(v_a_2065_, v_ref_2168_, v_a_2178_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v___y_2179_ = _res.v0;
v___y_2180_ = _res.v1;
}
if (v___y_2180_ == 0)
{
lean_dec(v___y_2179_);
v___y_2078_ = v_snd_2145_;
v___y_2079_ = v___y_2132_;
v___y_2080_ = v___y_2125_;
goto v___jp_2077_;
}
else
{
uint8_t v_tag_2181_; 
lean_dec(v_snd_2145_);
lean_dec(v___y_2132_);
lean_dec(v_snd_2048_);
v_tag_2181_ = 1;
struct lean_results_1 _res = {v___y_2179_, v_tag_2181_};
return _res;
}
}
else
{
lean_object* v_a_2182_; uint8_t v_tag_2183_; 
lean_dec(v_snd_2145_);
lean_dec(v___y_2132_);
lean_dec_ref(v_a_2065_);
lean_dec(v_snd_2048_);
v_a_2182_ = lean_ctor_get(v___x_2177_, 0);
lean_inc(v_a_2182_);
lean_dec_ref_known(v___x_2177_, 1);
v_tag_2183_ = 1;
struct lean_results_1 _res = {v_a_2182_, v_tag_2183_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2186_; uint8_t v_tag_2187_; 
lean_dec(v___x_2165_);
lean_del_object(v___x_2157_);
lean_del_object(v___x_2147_);
lean_dec(v_snd_2145_);
lean_dec(v___y_2132_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec(v_snd_2048_);
v_a_2186_ = lean_ctor_get(v___x_2166_, 0);
lean_inc(v_a_2186_);
lean_dec_ref_known(v___x_2166_, 1);
v_tag_2187_ = 1;
struct lean_results_1 _res = {v_a_2186_, v_tag_2187_};
return _res;
}
}
else
{
lean_object* v_a_2188_; uint8_t v_tag_2189_; 
lean_dec(v___x_2159_);
lean_del_object(v___x_2157_);
lean_del_object(v___x_2147_);
lean_dec(v_snd_2145_);
lean_dec(v___y_2132_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec(v_snd_2048_);
v_a_2188_ = lean_ctor_get(v___x_2160_, 0);
lean_inc(v_a_2188_);
lean_dec_ref_known(v___x_2160_, 1);
v_tag_2189_ = 1;
struct lean_results_1 _res = {v_a_2188_, v_tag_2189_};
return _res;
}
}
}
else
{
lean_dec(v___x_2154_);
lean_del_object(v___x_2147_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
v___y_2078_ = v_snd_2145_;
v___y_2079_ = v___y_2132_;
v___y_2080_ = v___y_2125_;
goto v___jp_2077_;
}
}
else
{
lean_del_object(v___x_2147_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
v___y_2078_ = v_snd_2145_;
v___y_2079_ = v___y_2132_;
v___y_2080_ = v___y_2125_;
goto v___jp_2077_;
}
}
}
}
}
else
{
uint8_t v_tag_2200_; 
lean_dec(v_fst_2138_);
lean_dec(v___y_2132_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2200_ = 1;
struct lean_results_1 _res = {v___y_2142_, v_tag_2200_};
return _res;
}
}
else
{
uint8_t v_tag_2201_; 
lean_dec(v___y_2132_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2136_, v_tag_2201_};
return _res;
}
}
else
{
uint8_t v_tag_2202_; 
lean_dec(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2132_, v_tag_2202_};
return _res;
}
}
else
{
uint8_t v_tag_2203_; 
lean_dec(v___y_2128_);
lean_dec(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2203_ = 1;
struct lean_results_1 _res = {v___y_2130_, v_tag_2203_};
return _res;
}
}
else
{
uint8_t v_tag_2204_; 
lean_dec(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec_ref(v_a_2065_);
lean_dec_ref(v___f_2064_);
lean_dec(v___x_2063_);
lean_dec_ref(v___x_2062_);
lean_dec_ref(v___x_2061_);
lean_dec_ref(v___x_2060_);
lean_dec_ref(v___f_2059_);
lean_dec_ref(v_snd_2058_);
lean_dec(v_discharge_x3f_2057_);
lean_dec_ref(v_simprocs_2056_);
lean_dec_ref(v___x_2055_);
lean_dec_ref(v___x_2050_);
lean_dec(v_snd_2048_);
v_tag_2204_ = 1;
struct lean_results_1 _res = {v___y_2128_, v_tag_2204_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___boxed(lean_object** _args){
lean_object* v_usingArg_2269_ = _args[0];
lean_object* v_snd_2270_ = _args[1];
lean_object* v___x_2271_ = _args[2];
lean_object* v___x_2272_ = _args[3];
lean_object* v___x_2273_ = _args[4];
lean_object* v_useReducible_2274_ = _args[5];
lean_object* v___x_2275_ = _args[6];
lean_object* v___x_2276_ = _args[7];
lean_object* v___x_2277_ = _args[8];
lean_object* v_simprocs_2278_ = _args[9];
lean_object* v_discharge_x3f_2279_ = _args[10];
lean_object* v_snd_2280_ = _args[11];
lean_object* v___f_2281_ = _args[12];
lean_object* v___x_2282_ = _args[13];
lean_object* v___x_2283_ = _args[14];
lean_object* v___x_2284_ = _args[15];
lean_object* v___x_2285_ = _args[16];
lean_object* v___f_2286_ = _args[17];
lean_object* v_a_2287_ = _args[18];
lean_object* v___x_2288_ = _args[19];
lean_object* v___f_2289_ = _args[20];
lean_object* v___y_2290_ = _args[21];
lean_object* v___y_2291_ = _args[22];
lean_object* v___y_2292_ = _args[23];
lean_object* v___y_2293_ = _args[24];
lean_object* v___y_2294_ = _args[25];
lean_object* v___y_2295_ = _args[26];
lean_object* v___y_2296_ = _args[27];
lean_object* v___y_2297_ = _args[28];
lean_object* v___y_2298_ = _args[29];
_start:
{
uint8_t v___x_86123__boxed_2299_; uint8_t v___x_86125__boxed_2300_; uint8_t v_useReducible_boxed_2301_; uint8_t v___x_86126__boxed_2302_; lean_object* v_res_2303_; 
v___x_86123__boxed_2299_ = lean_unbox(v___x_2271_);
v___x_86125__boxed_2300_ = lean_unbox(v___x_2273_);
v_useReducible_boxed_2301_ = lean_unbox(v_useReducible_2274_);
v___x_86126__boxed_2302_ = lean_unbox(v___x_2275_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5(v_usingArg_2269_, v_snd_2270_, v___x_86123__boxed_2299_, v___x_2272_, v___x_86125__boxed_2300_, v_useReducible_boxed_2301_, v___x_86126__boxed_2302_, v___x_2276_, v___x_2277_, v_simprocs_2278_, v_discharge_x3f_2279_, v_snd_2280_, v___f_2281_, v___x_2282_, v___x_2283_, v___x_2284_, v___x_2285_, v___f_2286_, v_a_2287_, v___x_2288_, v___f_2289_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
v_res_2303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2303_, 0, _res.v0);
}
lean_dec(v___y_2297_);
lean_dec_ref(v___y_2296_);
lean_dec(v___y_2295_);
lean_dec_ref(v___y_2294_);
lean_dec(v___y_2293_);
lean_dec_ref(v___y_2292_);
lean_dec(v___y_2291_);
lean_dec_ref(v___y_2290_);
lean_dec(v___x_2288_);
lean_dec(v___x_2276_);
return v_res_2303_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__0(void){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2304_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__1(void){
_start:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2305_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__0, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__0_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__0);
v___x_2306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2305_);
return v___x_2306_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__2(void){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2307_ = lean_unsigned_to_nat(32u);
v___x_2308_ = lean_mk_empty_array_with_capacity(v___x_2307_);
v___x_2309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2308_);
return v___x_2309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6(lean_object* v___x_2310_, lean_object* v_tk_2311_, lean_object* v___x_2312_, lean_object* v___x_2313_, lean_object* v___x_2314_, lean_object* v_simprocs_2315_, uint8_t v___x_2316_, lean_object* v_usingArg_2317_, lean_object* v___x_2318_, uint8_t v___x_2319_, uint8_t v_useReducible_2320_, uint8_t v___x_2321_, lean_object* v___x_2322_, lean_object* v___f_2323_, lean_object* v___x_2324_, lean_object* v___x_2325_, lean_object* v___x_2326_, lean_object* v___f_2327_, lean_object* v_a_2328_, lean_object* v_usingTk_x3f_2329_, lean_object* v_discharge_x3f_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
lean_object* v___y_2341_; 
if (!lean_is_scalar(v_usingTk_x3f_2329_))
{
lean_object* v_val_2405_; 
v_val_2405_ = lean_ctor_get(v_usingTk_x3f_2329_, 0);
lean_inc(v_val_2405_);
lean_dec_ref_known(v_usingTk_x3f_2329_, 1);
v___y_2341_ = v_val_2405_;
goto v___jp_2340_;
}
else
{
lean_object* v___x_2404_; 
v___x_2404_ = lean_box(0);
v___y_2341_ = v___x_2404_;
goto v___jp_2340_;
}
v___jp_2340_:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___y_2347_; uint8_t v___y_2348_; 
v___x_2342_ = lean_mk_empty_array_with_capacity(v___x_2310_);
v___x_2343_ = lean_array_push(v___x_2342_, v_tk_2311_);
v___x_2344_ = lean_array_push(v___x_2343_, v___y_2341_);
v___x_2345_ = lean_box(2);
lean_inc(v___x_2312_);
v___x_2346_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
lean_ctor_set(v___x_2346_, 1, v___x_2312_);
lean_ctor_set(v___x_2346_, 2, v___x_2344_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkInitialTacticInfo(v___x_2346_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2347_ = _res.v0;
v___y_2348_ = _res.v1;
}
if (v___y_2348_ == 0)
{
lean_object* v___f_2349_; lean_object* v___y_2350_; uint8_t v___y_2351_; 
v___f_2349_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__2___boxed), 11, 1);
lean_closure_set(v___f_2349_, 0, v___y_2347_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_2332_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2350_ = _res.v0;
v___y_2351_ = _res.v1;
}
if (v___y_2351_ == 0)
{
lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; size_t v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___y_2362_; uint8_t v___y_2363_; 
v___x_2352_ = lean_mk_empty_array_with_capacity(v___x_2313_);
v___x_2353_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__1, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__1_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__1);
lean_inc_n(v___x_2313_, 3);
v___x_2354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2353_);
lean_ctor_set(v___x_2354_, 1, v___x_2313_);
v___x_2355_ = lean_unsigned_to_nat(32u);
v___x_2356_ = lean_mk_empty_array_with_capacity(v___x_2355_);
v___x_2357_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__2, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__2_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___closed__2);
v___x_2358_ = ((size_t)5ULL);
v___x_2359_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2359_, 0, v___x_2357_);
lean_ctor_set(v___x_2359_, 1, v___x_2356_);
lean_ctor_set(v___x_2359_, 2, v___x_2313_);
lean_ctor_set(v___x_2359_, 3, v___x_2313_);
lean_ctor_set_usize(v___x_2359_, 4, v___x_2358_);
v___x_2360_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2353_);
lean_ctor_set(v___x_2360_, 1, v___x_2353_);
lean_ctor_set(v___x_2360_, 2, v___x_2353_);
lean_ctor_set(v___x_2360_, 3, v___x_2359_);
v___x_2361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2354_);
lean_ctor_set(v___x_2361_, 1, v___x_2360_);
lean_inc_ref(v___x_2361_);
lean_inc(v_discharge_x3f_2330_);
lean_inc_ref(v_simprocs_2315_);
lean_inc_ref(v___x_2314_);
{
struct lean_results_1 _res = l_Lean_Meta_simpGoal(v___y_2350_, v___x_2314_, v_simprocs_2315_, v_discharge_x3f_2330_, v___x_2316_, v___x_2352_, v___x_2361_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v_fst_2364_; 
v_fst_2364_ = lean_ctor_get(v___y_2362_, 0);
if (lean_obj_tag(v_fst_2364_) == 1)
{
lean_object* v_val_2365_; lean_object* v_snd_2366_; lean_object* v_snd_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2385_; 
lean_dec_ref_known(v___x_2361_, 2);
v_val_2365_ = lean_ctor_get(v_fst_2364_, 0);
lean_inc(v_val_2365_);
v_snd_2366_ = lean_ctor_get(v___y_2362_, 1);
lean_inc(v_snd_2366_);
lean_dec(v___y_2362_);
v_snd_2367_ = lean_ctor_get(v_val_2365_, 1);
v_isSharedCheck_2385_ = !lean_is_exclusive(v_val_2365_);
if (v_isSharedCheck_2385_ == 0)
{
lean_object* v_unused_2386_; 
v_unused_2386_ = lean_ctor_get(v_val_2365_, 0);
lean_dec(v_unused_2386_);
v___x_2369_ = v_val_2365_;
v_isShared_2370_ = v_isSharedCheck_2385_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_snd_2367_);
lean_dec(v_val_2365_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2385_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___y_2375_; lean_object* v___x_2376_; lean_object* v___x_2378_; 
v___x_2371_ = lean_box(v___x_2316_);
v___x_2372_ = lean_box(v___x_2319_);
v___x_2373_ = lean_box(v_useReducible_2320_);
v___x_2374_ = lean_box(v___x_2321_);
lean_inc_n(v_snd_2367_, 2);
v___y_2375_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__5___boxed), 30, 21);
lean_closure_set(v___y_2375_, 0, v_usingArg_2317_);
lean_closure_set(v___y_2375_, 1, v_snd_2367_);
lean_closure_set(v___y_2375_, 2, v___x_2371_);
lean_closure_set(v___y_2375_, 3, v___x_2318_);
lean_closure_set(v___y_2375_, 4, v___x_2372_);
lean_closure_set(v___y_2375_, 5, v___x_2373_);
lean_closure_set(v___y_2375_, 6, v___x_2374_);
lean_closure_set(v___y_2375_, 7, v___x_2322_);
lean_closure_set(v___y_2375_, 8, v___x_2314_);
lean_closure_set(v___y_2375_, 9, v_simprocs_2315_);
lean_closure_set(v___y_2375_, 10, v_discharge_x3f_2330_);
lean_closure_set(v___y_2375_, 11, v_snd_2366_);
lean_closure_set(v___y_2375_, 12, v___f_2323_);
lean_closure_set(v___y_2375_, 13, v___x_2324_);
lean_closure_set(v___y_2375_, 14, v___x_2325_);
lean_closure_set(v___y_2375_, 15, v___x_2326_);
lean_closure_set(v___y_2375_, 16, v___x_2312_);
lean_closure_set(v___y_2375_, 17, v___f_2327_);
lean_closure_set(v___y_2375_, 18, v_a_2328_);
lean_closure_set(v___y_2375_, 19, v___x_2313_);
lean_closure_set(v___y_2375_, 20, v___f_2349_);
v___x_2376_ = lean_box(0);
if (v_isShared_2370_ == 0)
{
lean_ctor_set_tag(v___x_2369_, 1);
lean_ctor_set(v___x_2369_, 1, v___x_2376_);
lean_ctor_set(v___x_2369_, 0, v_snd_2367_);
v___x_2378_ = v___x_2369_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v_snd_2367_);
lean_ctor_set(v_reuseFailAlloc_2384_, 1, v___x_2376_);
v___x_2378_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
lean_object* v___y_2379_; uint8_t v___y_2380_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_2378_, v___y_2332_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2379_ = _res.v0;
v___y_2380_ = _res.v1;
}
if (v___y_2380_ == 0)
{
lean_dec(v___y_2379_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__3___redArg(v_snd_2367_, v___y_2375_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
}
else
{
uint8_t v_tag_2383_; 
lean_dec_ref(v___y_2375_);
lean_dec(v_snd_2367_);
v_tag_2383_ = 1;
struct lean_results_1 _res = {v___y_2379_, v_tag_2383_};
return _res;
}
}
}
}
else
{
lean_object* v___y_2387_; uint8_t v___y_2388_; uint8_t v___x_2389_; 
lean_dec(v___y_2362_);
lean_dec_ref(v___f_2349_);
lean_dec(v_discharge_x3f_2330_);
lean_dec_ref(v___x_2326_);
lean_dec_ref(v___x_2325_);
lean_dec_ref(v___x_2324_);
lean_dec_ref(v___f_2323_);
lean_dec(v___x_2322_);
lean_dec_ref(v___x_2318_);
lean_dec(v_usingArg_2317_);
lean_dec_ref(v_simprocs_2315_);
lean_dec_ref(v___x_2314_);
lean_dec(v___x_2313_);
lean_dec(v___x_2312_);
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2(v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2387_ = _res.v0;
v___y_2388_ = _res.v1;
}
v___x_2389_ = l_Lean_Elab_Tactic_Simpa_getLinterUnnecessarySimpa(v___y_2387_);
lean_dec(v___y_2387_);
if (v___x_2389_ == 0)
{
uint8_t v_tag_2390_; 
lean_dec_ref(v_a_2328_);
lean_dec_ref(v___f_2327_);
v_tag_2390_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2390_};
return _res;
}
else
{
lean_object* v_ref_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; 
v_ref_2391_ = lean_ctor_get(v___y_2337_, 2);
v___x_2392_ = lean_box(0);
lean_inc(v___y_2338_);
lean_inc_ref(v___y_2337_);
lean_inc(v___y_2336_);
lean_inc_ref(v___y_2335_);
lean_inc(v___y_2334_);
lean_inc_ref(v___y_2333_);
lean_inc(v___y_2332_);
lean_inc_ref(v___y_2331_);
v___x_2393_ = lean_apply_10(v___f_2327_, v___x_2392_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, lean_box(0));
if (lean_ptr_tag(v___x_2393_) == 0)
{
lean_object* v_a_2394_; lean_object* v___y_2395_; uint8_t v___y_2396_; 
v_a_2394_ = lean_ctor_get(v___x_2393_, 0);
lean_inc(v_a_2394_);
lean_dec_ref_known(v___x_2393_, 1);
lean_inc(v_ref_2391_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa(v_a_2328_, v_ref_2391_, v_a_2394_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v___y_2395_ = _res.v0;
v___y_2396_ = _res.v1;
}
if (v___y_2396_ == 0)
{
uint8_t v_tag_2397_; 
lean_dec(v___y_2395_);
v_tag_2397_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2397_};
return _res;
}
else
{
uint8_t v_tag_2398_; 
lean_dec_ref_known(v___x_2361_, 2);
v_tag_2398_ = 1;
struct lean_results_1 _res = {v___y_2395_, v_tag_2398_};
return _res;
}
}
else
{
lean_object* v_a_2399_; uint8_t v_tag_2400_; 
lean_dec_ref_known(v___x_2361_, 2);
lean_dec_ref(v_a_2328_);
v_a_2399_ = lean_ctor_get(v___x_2393_, 0);
lean_inc(v_a_2399_);
lean_dec_ref_known(v___x_2393_, 1);
v_tag_2400_ = 1;
struct lean_results_1 _res = {v_a_2399_, v_tag_2400_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2401_; 
lean_dec_ref_known(v___x_2361_, 2);
lean_dec_ref(v___f_2349_);
lean_dec(v_discharge_x3f_2330_);
lean_dec_ref(v_a_2328_);
lean_dec_ref(v___f_2327_);
lean_dec_ref(v___x_2326_);
lean_dec_ref(v___x_2325_);
lean_dec_ref(v___x_2324_);
lean_dec_ref(v___f_2323_);
lean_dec(v___x_2322_);
lean_dec_ref(v___x_2318_);
lean_dec(v_usingArg_2317_);
lean_dec_ref(v_simprocs_2315_);
lean_dec_ref(v___x_2314_);
lean_dec(v___x_2313_);
lean_dec(v___x_2312_);
v_tag_2401_ = 1;
struct lean_results_1 _res = {v___y_2362_, v_tag_2401_};
return _res;
}
}
else
{
uint8_t v_tag_2402_; 
lean_dec_ref(v___f_2349_);
lean_dec(v_discharge_x3f_2330_);
lean_dec_ref(v_a_2328_);
lean_dec_ref(v___f_2327_);
lean_dec_ref(v___x_2326_);
lean_dec_ref(v___x_2325_);
lean_dec_ref(v___x_2324_);
lean_dec_ref(v___f_2323_);
lean_dec(v___x_2322_);
lean_dec_ref(v___x_2318_);
lean_dec(v_usingArg_2317_);
lean_dec_ref(v_simprocs_2315_);
lean_dec_ref(v___x_2314_);
lean_dec(v___x_2313_);
lean_dec(v___x_2312_);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___y_2350_, v_tag_2402_};
return _res;
}
}
else
{
uint8_t v_tag_2403_; 
lean_dec(v_discharge_x3f_2330_);
lean_dec_ref(v_a_2328_);
lean_dec_ref(v___f_2327_);
lean_dec_ref(v___x_2326_);
lean_dec_ref(v___x_2325_);
lean_dec_ref(v___x_2324_);
lean_dec_ref(v___f_2323_);
lean_dec(v___x_2322_);
lean_dec_ref(v___x_2318_);
lean_dec(v_usingArg_2317_);
lean_dec_ref(v_simprocs_2315_);
lean_dec_ref(v___x_2314_);
lean_dec(v___x_2313_);
lean_dec(v___x_2312_);
v_tag_2403_ = 1;
struct lean_results_1 _res = {v___y_2347_, v_tag_2403_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___boxed(lean_object** _args){
lean_object* v___x_2406_ = _args[0];
lean_object* v_tk_2407_ = _args[1];
lean_object* v___x_2408_ = _args[2];
lean_object* v___x_2409_ = _args[3];
lean_object* v___x_2410_ = _args[4];
lean_object* v_simprocs_2411_ = _args[5];
lean_object* v___x_2412_ = _args[6];
lean_object* v_usingArg_2413_ = _args[7];
lean_object* v___x_2414_ = _args[8];
lean_object* v___x_2415_ = _args[9];
lean_object* v_useReducible_2416_ = _args[10];
lean_object* v___x_2417_ = _args[11];
lean_object* v___x_2418_ = _args[12];
lean_object* v___f_2419_ = _args[13];
lean_object* v___x_2420_ = _args[14];
lean_object* v___x_2421_ = _args[15];
lean_object* v___x_2422_ = _args[16];
lean_object* v___f_2423_ = _args[17];
lean_object* v_a_2424_ = _args[18];
lean_object* v_usingTk_x3f_2425_ = _args[19];
lean_object* v_discharge_x3f_2426_ = _args[20];
lean_object* v___y_2427_ = _args[21];
lean_object* v___y_2428_ = _args[22];
lean_object* v___y_2429_ = _args[23];
lean_object* v___y_2430_ = _args[24];
lean_object* v___y_2431_ = _args[25];
lean_object* v___y_2432_ = _args[26];
lean_object* v___y_2433_ = _args[27];
lean_object* v___y_2434_ = _args[28];
lean_object* v___y_2435_ = _args[29];
_start:
{
uint8_t v___x_86628__boxed_2436_; uint8_t v___x_86630__boxed_2437_; uint8_t v_useReducible_boxed_2438_; uint8_t v___x_86631__boxed_2439_; lean_object* v_res_2440_; 
v___x_86628__boxed_2436_ = lean_unbox(v___x_2412_);
v___x_86630__boxed_2437_ = lean_unbox(v___x_2415_);
v_useReducible_boxed_2438_ = lean_unbox(v_useReducible_2416_);
v___x_86631__boxed_2439_ = lean_unbox(v___x_2417_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6(v___x_2406_, v_tk_2407_, v___x_2408_, v___x_2409_, v___x_2410_, v_simprocs_2411_, v___x_86628__boxed_2436_, v_usingArg_2413_, v___x_2414_, v___x_86630__boxed_2437_, v_useReducible_boxed_2438_, v___x_86631__boxed_2439_, v___x_2418_, v___f_2419_, v___x_2420_, v___x_2421_, v___x_2422_, v___f_2423_, v_a_2424_, v_usingTk_x3f_2425_, v_discharge_x3f_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_);
v_res_2440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2440_, 0, _res.v0);
}
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec_ref(v___y_2431_);
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec(v___y_2428_);
lean_dec_ref(v___y_2427_);
lean_dec(v___x_2406_);
return v_res_2440_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__4(void){
_start:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2445_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__3));
v___x_2446_ = lean_unsigned_to_nat(38u);
v___x_2447_ = lean_unsigned_to_nat(159u);
v___x_2448_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__2));
v___x_2449_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__1));
v___x_2450_ = l_mkPanicMessageWithDecl(v___x_2449_, v___x_2448_, v___x_2447_, v___x_2446_, v___x_2445_);
return v___x_2450_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12(void){
_start:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2458_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__3));
v___x_2459_ = lean_unsigned_to_nat(15u);
v___x_2460_ = lean_unsigned_to_nat(160u);
v___x_2461_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__2));
v___x_2462_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__1));
v___x_2463_ = l_mkPanicMessageWithDecl(v___x_2462_, v___x_2461_, v___x_2460_, v___x_2459_, v___x_2458_);
return v___x_2463_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7(lean_object* v_tk_2465_, lean_object* v___x_2466_, lean_object* v___x_2467_, lean_object* v___x_2468_, lean_object* v___x_2469_, uint8_t v___x_2470_, lean_object* v___x_2471_, lean_object* v___x_2472_, uint8_t v_useReducible_2473_, lean_object* v___f_2474_, lean_object* v___x_2475_, lean_object* v___x_2476_, lean_object* v___x_2477_, lean_object* v___x_2478_, lean_object* v___x_2479_, lean_object* v___x_2480_, lean_object* v_usingArg_2481_, lean_object* v___x_2482_, uint8_t v___x_2483_, lean_object* v___f_2484_, lean_object* v_usingTk_x3f_2485_, lean_object* v_squeeze_2486_, lean_object* v_unfold_2487_, lean_object* v_args_2488_, lean_object* v_only_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_){
_start:
{
lean_object* v___y_2501_; lean_object* v___y_2505_; lean_object* v_stx_2506_; lean_object* v___y_2507_; lean_object* v_ref_2508_; lean_object* v___y_2509_; lean_object* v___y_2522_; lean_object* v_stx_2523_; lean_object* v___y_2524_; lean_object* v___y_2525_; lean_object* v___y_2528_; lean_object* v___y_2529_; lean_object* v___y_2530_; lean_object* v___y_2531_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v___y_2535_; lean_object* v___y_2536_; lean_object* v___y_2541_; uint8_t v___y_2542_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_2492_, v___y_2494_, v___y_2496_, v___y_2498_);
v___y_2541_ = _res.v0;
v___y_2542_ = _res.v1;
}
if (v___y_2542_ == 0)
{
lean_object* v_ref_2543_; uint8_t v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2568_; lean_object* v___y_2569_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___y_2696_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; lean_object* v___y_2726_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2731_; lean_object* v___y_2732_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v___y_2818_; lean_object* v___y_2819_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; uint8_t v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; uint8_t v___y_2933_; lean_object* v___y_2934_; lean_object* v_args_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; uint8_t v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v_only_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2989_; uint8_t v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_3021_; lean_object* v___y_3022_; uint8_t v___y_3023_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; uint8_t v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3052_; lean_object* v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3090_; 
v_ref_2543_ = lean_ctor_get(v___y_2497_, 2);
v___x_2544_ = 0;
v___x_2545_ = l_Lean_SourceInfo_fromRef(v_ref_2543_, v___x_2544_);
v___x_2546_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__0));
lean_inc_ref(v___x_2468_);
lean_inc_ref(v___x_2467_);
lean_inc_ref(v___x_2466_);
v___x_2547_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2546_);
lean_inc(v___x_2545_);
v___x_2548_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2545_);
lean_ctor_set(v___x_2548_, 1, v___x_2546_);
v___x_2549_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2));
v___x_2550_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3);
if (!lean_is_scalar(v___y_2490_))
{
lean_object* v_val_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v_val_3100_ = lean_ctor_get(v___y_2490_, 0);
lean_inc(v_val_3100_);
lean_dec_ref_known(v___y_2490_, 1);
v___x_3101_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___x_3102_ = lean_array_push(v___x_3101_, v_val_3100_);
v___y_3090_ = v___x_3102_;
goto v___jp_3089_;
}
else
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_3090_ = v___x_3099_;
goto v___jp_3089_;
}
v___jp_2551_:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2563_ = l_Array_append___redArg(v___x_2550_, v___y_2562_);
lean_dec_ref(v___y_2562_);
lean_inc_n(v___y_2552_, 2);
v___x_2564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2564_, 0, v___y_2552_);
lean_ctor_set(v___x_2564_, 1, v___x_2549_);
lean_ctor_set(v___x_2564_, 2, v___x_2563_);
v___x_2565_ = l_Lean_Syntax_node5(v___y_2552_, v___x_2471_, v___y_2554_, v___y_2559_, v___y_2553_, v___y_2555_, v___x_2564_);
v___x_2566_ = l_Lean_Syntax_node2(v___y_2552_, v___y_2557_, v___y_2561_, v___x_2565_);
v___y_2522_ = v___y_2556_;
v_stx_2523_ = v___x_2566_;
v___y_2524_ = v___y_2560_;
v___y_2525_ = v___y_2558_;
goto v___jp_2521_;
}
v___jp_2567_:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2579_ = l_Array_append___redArg(v___x_2550_, v___y_2578_);
lean_dec_ref(v___y_2578_);
lean_inc(v___y_2568_);
v___x_2580_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2580_, 0, v___y_2568_);
lean_ctor_set(v___x_2580_, 1, v___x_2549_);
lean_ctor_set(v___x_2580_, 2, v___x_2579_);
if (lean_obj_tag(v___y_2571_) == 1)
{
lean_object* v_val_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; 
lean_dec(v___x_2469_);
v_val_2581_ = lean_ctor_get(v___y_2571_, 0);
lean_inc(v_val_2581_);
lean_dec_ref_known(v___y_2571_, 1);
v___x_2582_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__5));
lean_inc(v___y_2568_);
v___x_2583_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___y_2568_);
lean_ctor_set(v___x_2583_, 1, v___x_2582_);
v___x_2584_ = l_Array_mkArray2___redArg(v___x_2583_, v_val_2581_);
v___y_2552_ = v___y_2568_;
v___y_2553_ = v___y_2569_;
v___y_2554_ = v___y_2570_;
v___y_2555_ = v___x_2580_;
v___y_2556_ = v___y_2572_;
v___y_2557_ = v___y_2573_;
v___y_2558_ = v___y_2574_;
v___y_2559_ = v___y_2575_;
v___y_2560_ = v___y_2577_;
v___y_2561_ = v___y_2576_;
v___y_2562_ = v___x_2584_;
goto v___jp_2551_;
}
else
{
lean_object* v___x_2585_; 
lean_dec(v___y_2571_);
v___x_2585_ = lean_mk_empty_array_with_capacity(v___x_2469_);
lean_dec(v___x_2469_);
v___y_2552_ = v___y_2568_;
v___y_2553_ = v___y_2569_;
v___y_2554_ = v___y_2570_;
v___y_2555_ = v___x_2580_;
v___y_2556_ = v___y_2572_;
v___y_2557_ = v___y_2573_;
v___y_2558_ = v___y_2574_;
v___y_2559_ = v___y_2575_;
v___y_2560_ = v___y_2577_;
v___y_2561_ = v___y_2576_;
v___y_2562_ = v___x_2585_;
goto v___jp_2551_;
}
}
v___jp_2586_:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2598_ = l_Array_append___redArg(v___x_2550_, v___y_2597_);
lean_dec_ref(v___y_2597_);
lean_inc(v___y_2587_);
v___x_2599_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2599_, 0, v___y_2587_);
lean_ctor_set(v___x_2599_, 1, v___x_2549_);
lean_ctor_set(v___x_2599_, 2, v___x_2598_);
if (lean_obj_tag(v___y_2589_) == 1)
{
lean_object* v_val_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; 
v_val_2600_ = lean_ctor_get(v___y_2589_, 0);
lean_inc(v_val_2600_);
lean_dec_ref_known(v___y_2589_, 1);
v___x_2601_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12));
v___x_2602_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2601_);
v___x_2603_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___y_2587_, 4);
v___x_2604_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2604_, 0, v___y_2587_);
lean_ctor_set(v___x_2604_, 1, v___x_2603_);
v___x_2605_ = l_Array_append___redArg(v___x_2550_, v_val_2600_);
lean_dec(v_val_2600_);
v___x_2606_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2606_, 0, v___y_2587_);
lean_ctor_set(v___x_2606_, 1, v___x_2549_);
lean_ctor_set(v___x_2606_, 2, v___x_2605_);
v___x_2607_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_2608_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2608_, 0, v___y_2587_);
lean_ctor_set(v___x_2608_, 1, v___x_2607_);
v___x_2609_ = l_Lean_Syntax_node3(v___y_2587_, v___x_2602_, v___x_2604_, v___x_2606_, v___x_2608_);
v___x_2610_ = l_Array_mkArray1___redArg(v___x_2609_);
v___y_2568_ = v___y_2587_;
v___y_2569_ = v___x_2599_;
v___y_2570_ = v___y_2588_;
v___y_2571_ = v___y_2590_;
v___y_2572_ = v___y_2591_;
v___y_2573_ = v___y_2592_;
v___y_2574_ = v___y_2593_;
v___y_2575_ = v___y_2594_;
v___y_2576_ = v___y_2596_;
v___y_2577_ = v___y_2595_;
v___y_2578_ = v___x_2610_;
goto v___jp_2567_;
}
else
{
lean_object* v___x_2611_; 
lean_dec(v___y_2589_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2611_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2568_ = v___y_2587_;
v___y_2569_ = v___x_2599_;
v___y_2570_ = v___y_2588_;
v___y_2571_ = v___y_2590_;
v___y_2572_ = v___y_2591_;
v___y_2573_ = v___y_2592_;
v___y_2574_ = v___y_2593_;
v___y_2575_ = v___y_2594_;
v___y_2576_ = v___y_2596_;
v___y_2577_ = v___y_2595_;
v___y_2578_ = v___x_2611_;
goto v___jp_2567_;
}
}
v___jp_2612_:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2624_ = l_Array_append___redArg(v___x_2550_, v___y_2623_);
lean_dec_ref(v___y_2623_);
lean_inc(v___y_2613_);
v___x_2625_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2625_, 0, v___y_2613_);
lean_ctor_set(v___x_2625_, 1, v___x_2549_);
lean_ctor_set(v___x_2625_, 2, v___x_2624_);
if (lean_obj_tag(v___y_2616_) == 1)
{
lean_object* v_val_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v_val_2626_ = lean_ctor_get(v___y_2616_, 0);
lean_inc(v_val_2626_);
lean_dec_ref_known(v___y_2616_, 1);
v___x_2627_ = l_Lean_SourceInfo_fromRef(v_val_2626_, v___x_2470_);
lean_dec(v_val_2626_);
v___x_2628_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_2629_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2627_);
lean_ctor_set(v___x_2629_, 1, v___x_2628_);
v___x_2630_ = l_Array_mkArray1___redArg(v___x_2629_);
v___y_2587_ = v___y_2613_;
v___y_2588_ = v___y_2614_;
v___y_2589_ = v___y_2615_;
v___y_2590_ = v___y_2617_;
v___y_2591_ = v___y_2618_;
v___y_2592_ = v___y_2619_;
v___y_2593_ = v___y_2620_;
v___y_2594_ = v___x_2625_;
v___y_2595_ = v___y_2622_;
v___y_2596_ = v___y_2621_;
v___y_2597_ = v___x_2630_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2631_; 
lean_dec(v___y_2616_);
v___x_2631_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2587_ = v___y_2613_;
v___y_2588_ = v___y_2614_;
v___y_2589_ = v___y_2615_;
v___y_2590_ = v___y_2617_;
v___y_2591_ = v___y_2618_;
v___y_2592_ = v___y_2619_;
v___y_2593_ = v___y_2620_;
v___y_2594_ = v___x_2625_;
v___y_2595_ = v___y_2622_;
v___y_2596_ = v___y_2621_;
v___y_2597_ = v___x_2631_;
goto v___jp_2586_;
}
}
v___jp_2632_:
{
lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; 
v___x_2647_ = l_Array_append___redArg(v___x_2550_, v___y_2646_);
lean_dec_ref(v___y_2646_);
lean_inc_n(v___y_2635_, 3);
v___x_2648_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2648_, 0, v___y_2635_);
lean_ctor_set(v___x_2648_, 1, v___x_2549_);
lean_ctor_set(v___x_2648_, 2, v___x_2647_);
v___x_2649_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__6));
v___x_2650_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___y_2635_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
v___x_2651_ = l_Lean_Syntax_node6(v___y_2635_, v___y_2639_, v___y_2640_, v___y_2633_, v___y_2634_, v___x_2648_, v___x_2650_, v___y_2636_);
v___x_2652_ = l_Lean_Syntax_node4(v___y_2635_, v___y_2638_, v___y_2642_, v___y_2641_, v___y_2637_, v___x_2651_);
v___y_2522_ = v___y_2643_;
v_stx_2523_ = v___x_2652_;
v___y_2524_ = v___y_2645_;
v___y_2525_ = v___y_2644_;
goto v___jp_2521_;
}
v___jp_2653_:
{
lean_object* v___x_2668_; lean_object* v___x_2669_; 
v___x_2668_ = l_Array_append___redArg(v___x_2550_, v___y_2667_);
lean_dec_ref(v___y_2667_);
lean_inc(v___y_2656_);
v___x_2669_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2669_, 0, v___y_2656_);
lean_ctor_set(v___x_2669_, 1, v___x_2549_);
lean_ctor_set(v___x_2669_, 2, v___x_2668_);
if (lean_obj_tag(v___y_2655_) == 1)
{
lean_object* v_val_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
lean_dec(v___x_2469_);
v_val_2670_ = lean_ctor_get(v___y_2655_, 0);
lean_inc(v_val_2670_);
lean_dec_ref_known(v___y_2655_, 1);
v___x_2671_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12));
v___x_2672_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2671_);
v___x_2673_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___y_2656_, 4);
v___x_2674_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___y_2656_);
lean_ctor_set(v___x_2674_, 1, v___x_2673_);
v___x_2675_ = l_Array_append___redArg(v___x_2550_, v_val_2670_);
lean_dec(v_val_2670_);
v___x_2676_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2676_, 0, v___y_2656_);
lean_ctor_set(v___x_2676_, 1, v___x_2549_);
lean_ctor_set(v___x_2676_, 2, v___x_2675_);
v___x_2677_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_2678_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2678_, 0, v___y_2656_);
lean_ctor_set(v___x_2678_, 1, v___x_2677_);
v___x_2679_ = l_Lean_Syntax_node3(v___y_2656_, v___x_2672_, v___x_2674_, v___x_2676_, v___x_2678_);
v___x_2680_ = l_Array_mkArray1___redArg(v___x_2679_);
v___y_2633_ = v___y_2654_;
v___y_2634_ = v___x_2669_;
v___y_2635_ = v___y_2656_;
v___y_2636_ = v___y_2657_;
v___y_2637_ = v___y_2658_;
v___y_2638_ = v___y_2659_;
v___y_2639_ = v___y_2660_;
v___y_2640_ = v___y_2661_;
v___y_2641_ = v___y_2662_;
v___y_2642_ = v___y_2663_;
v___y_2643_ = v___y_2664_;
v___y_2644_ = v___y_2665_;
v___y_2645_ = v___y_2666_;
v___y_2646_ = v___x_2680_;
goto v___jp_2632_;
}
else
{
lean_object* v___x_2681_; 
lean_dec(v___y_2655_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2681_ = lean_mk_empty_array_with_capacity(v___x_2469_);
lean_dec(v___x_2469_);
v___y_2633_ = v___y_2654_;
v___y_2634_ = v___x_2669_;
v___y_2635_ = v___y_2656_;
v___y_2636_ = v___y_2657_;
v___y_2637_ = v___y_2658_;
v___y_2638_ = v___y_2659_;
v___y_2639_ = v___y_2660_;
v___y_2640_ = v___y_2661_;
v___y_2641_ = v___y_2662_;
v___y_2642_ = v___y_2663_;
v___y_2643_ = v___y_2664_;
v___y_2644_ = v___y_2665_;
v___y_2645_ = v___y_2666_;
v___y_2646_ = v___x_2681_;
goto v___jp_2632_;
}
}
v___jp_2682_:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; 
v___x_2697_ = l_Array_append___redArg(v___x_2550_, v___y_2696_);
lean_dec_ref(v___y_2696_);
lean_inc(v___y_2684_);
v___x_2698_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2698_, 0, v___y_2684_);
lean_ctor_set(v___x_2698_, 1, v___x_2549_);
lean_ctor_set(v___x_2698_, 2, v___x_2697_);
if (lean_obj_tag(v___y_2691_) == 1)
{
lean_object* v_val_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v_val_2699_ = lean_ctor_get(v___y_2691_, 0);
lean_inc(v_val_2699_);
lean_dec_ref_known(v___y_2691_, 1);
v___x_2700_ = l_Lean_SourceInfo_fromRef(v_val_2699_, v___x_2470_);
lean_dec(v_val_2699_);
v___x_2701_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_2702_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2700_);
lean_ctor_set(v___x_2702_, 1, v___x_2701_);
v___x_2703_ = l_Array_mkArray1___redArg(v___x_2702_);
v___y_2654_ = v___x_2698_;
v___y_2655_ = v___y_2683_;
v___y_2656_ = v___y_2684_;
v___y_2657_ = v___y_2685_;
v___y_2658_ = v___y_2686_;
v___y_2659_ = v___y_2687_;
v___y_2660_ = v___y_2688_;
v___y_2661_ = v___y_2689_;
v___y_2662_ = v___y_2690_;
v___y_2663_ = v___y_2692_;
v___y_2664_ = v___y_2693_;
v___y_2665_ = v___y_2694_;
v___y_2666_ = v___y_2695_;
v___y_2667_ = v___x_2703_;
goto v___jp_2653_;
}
else
{
lean_object* v___x_2704_; 
lean_dec(v___y_2691_);
v___x_2704_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2654_ = v___x_2698_;
v___y_2655_ = v___y_2683_;
v___y_2656_ = v___y_2684_;
v___y_2657_ = v___y_2685_;
v___y_2658_ = v___y_2686_;
v___y_2659_ = v___y_2687_;
v___y_2660_ = v___y_2688_;
v___y_2661_ = v___y_2689_;
v___y_2662_ = v___y_2690_;
v___y_2663_ = v___y_2692_;
v___y_2664_ = v___y_2693_;
v___y_2665_ = v___y_2694_;
v___y_2666_ = v___y_2695_;
v___y_2667_ = v___x_2704_;
goto v___jp_2653_;
}
}
v___jp_2705_:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___x_2717_ = l_Array_append___redArg(v___x_2550_, v___y_2716_);
lean_dec_ref(v___y_2716_);
lean_inc_n(v___y_2707_, 2);
v___x_2718_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2718_, 0, v___y_2707_);
lean_ctor_set(v___x_2718_, 1, v___x_2549_);
lean_ctor_set(v___x_2718_, 2, v___x_2717_);
v___x_2719_ = l_Lean_Syntax_node5(v___y_2707_, v___x_2471_, v___y_2706_, v___y_2713_, v___y_2714_, v___y_2710_, v___x_2718_);
lean_inc(v___y_2708_);
v___x_2720_ = l_Lean_Syntax_node4(v___y_2707_, v___x_2472_, v___y_2711_, v___y_2708_, v___y_2708_, v___x_2719_);
v___y_2522_ = v___y_2709_;
v_stx_2523_ = v___x_2720_;
v___y_2524_ = v___y_2715_;
v___y_2525_ = v___y_2712_;
goto v___jp_2521_;
}
v___jp_2721_:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2733_ = l_Array_append___redArg(v___x_2550_, v___y_2732_);
lean_dec_ref(v___y_2732_);
lean_inc(v___y_2723_);
v___x_2734_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2734_, 0, v___y_2723_);
lean_ctor_set(v___x_2734_, 1, v___x_2549_);
lean_ctor_set(v___x_2734_, 2, v___x_2733_);
if (lean_obj_tag(v___y_2724_) == 1)
{
lean_object* v_val_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
lean_dec(v___x_2469_);
v_val_2735_ = lean_ctor_get(v___y_2724_, 0);
lean_inc(v_val_2735_);
lean_dec_ref_known(v___y_2724_, 1);
v___x_2736_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__5));
lean_inc(v___y_2723_);
v___x_2737_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2737_, 0, v___y_2723_);
lean_ctor_set(v___x_2737_, 1, v___x_2736_);
v___x_2738_ = l_Array_mkArray2___redArg(v___x_2737_, v_val_2735_);
v___y_2706_ = v___y_2722_;
v___y_2707_ = v___y_2723_;
v___y_2708_ = v___y_2725_;
v___y_2709_ = v___y_2726_;
v___y_2710_ = v___x_2734_;
v___y_2711_ = v___y_2727_;
v___y_2712_ = v___y_2729_;
v___y_2713_ = v___y_2728_;
v___y_2714_ = v___y_2730_;
v___y_2715_ = v___y_2731_;
v___y_2716_ = v___x_2738_;
goto v___jp_2705_;
}
else
{
lean_object* v___x_2739_; 
lean_dec(v___y_2724_);
v___x_2739_ = lean_mk_empty_array_with_capacity(v___x_2469_);
lean_dec(v___x_2469_);
v___y_2706_ = v___y_2722_;
v___y_2707_ = v___y_2723_;
v___y_2708_ = v___y_2725_;
v___y_2709_ = v___y_2726_;
v___y_2710_ = v___x_2734_;
v___y_2711_ = v___y_2727_;
v___y_2712_ = v___y_2729_;
v___y_2713_ = v___y_2728_;
v___y_2714_ = v___y_2730_;
v___y_2715_ = v___y_2731_;
v___y_2716_ = v___x_2739_;
goto v___jp_2705_;
}
}
v___jp_2740_:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2752_ = l_Array_append___redArg(v___x_2550_, v___y_2751_);
lean_dec_ref(v___y_2751_);
lean_inc(v___y_2743_);
v___x_2753_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2753_, 0, v___y_2743_);
lean_ctor_set(v___x_2753_, 1, v___x_2549_);
lean_ctor_set(v___x_2753_, 2, v___x_2752_);
if (lean_obj_tag(v___y_2742_) == 1)
{
lean_object* v_val_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; 
v_val_2754_ = lean_ctor_get(v___y_2742_, 0);
lean_inc(v_val_2754_);
lean_dec_ref_known(v___y_2742_, 1);
v___x_2755_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12));
v___x_2756_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2755_);
v___x_2757_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___y_2743_, 4);
v___x_2758_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___y_2743_);
lean_ctor_set(v___x_2758_, 1, v___x_2757_);
v___x_2759_ = l_Array_append___redArg(v___x_2550_, v_val_2754_);
lean_dec(v_val_2754_);
v___x_2760_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2760_, 0, v___y_2743_);
lean_ctor_set(v___x_2760_, 1, v___x_2549_);
lean_ctor_set(v___x_2760_, 2, v___x_2759_);
v___x_2761_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_2762_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2762_, 0, v___y_2743_);
lean_ctor_set(v___x_2762_, 1, v___x_2761_);
v___x_2763_ = l_Lean_Syntax_node3(v___y_2743_, v___x_2756_, v___x_2758_, v___x_2760_, v___x_2762_);
v___x_2764_ = l_Array_mkArray1___redArg(v___x_2763_);
v___y_2722_ = v___y_2741_;
v___y_2723_ = v___y_2743_;
v___y_2724_ = v___y_2745_;
v___y_2725_ = v___y_2744_;
v___y_2726_ = v___y_2746_;
v___y_2727_ = v___y_2747_;
v___y_2728_ = v___y_2749_;
v___y_2729_ = v___y_2748_;
v___y_2730_ = v___x_2753_;
v___y_2731_ = v___y_2750_;
v___y_2732_ = v___x_2764_;
goto v___jp_2721_;
}
else
{
lean_object* v___x_2765_; 
lean_dec(v___y_2742_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2765_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2722_ = v___y_2741_;
v___y_2723_ = v___y_2743_;
v___y_2724_ = v___y_2745_;
v___y_2725_ = v___y_2744_;
v___y_2726_ = v___y_2746_;
v___y_2727_ = v___y_2747_;
v___y_2728_ = v___y_2749_;
v___y_2729_ = v___y_2748_;
v___y_2730_ = v___x_2753_;
v___y_2731_ = v___y_2750_;
v___y_2732_ = v___x_2765_;
goto v___jp_2721_;
}
}
v___jp_2766_:
{
lean_object* v___x_2778_; lean_object* v___x_2779_; 
v___x_2778_ = l_Array_append___redArg(v___x_2550_, v___y_2777_);
lean_dec_ref(v___y_2777_);
lean_inc(v___y_2769_);
v___x_2779_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2779_, 0, v___y_2769_);
lean_ctor_set(v___x_2779_, 1, v___x_2549_);
lean_ctor_set(v___x_2779_, 2, v___x_2778_);
if (lean_obj_tag(v___y_2770_) == 1)
{
lean_object* v_val_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; 
v_val_2780_ = lean_ctor_get(v___y_2770_, 0);
lean_inc(v_val_2780_);
lean_dec_ref_known(v___y_2770_, 1);
v___x_2781_ = l_Lean_SourceInfo_fromRef(v_val_2780_, v___x_2470_);
lean_dec(v_val_2780_);
v___x_2782_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_2783_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2781_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
v___x_2784_ = l_Array_mkArray1___redArg(v___x_2783_);
v___y_2741_ = v___y_2767_;
v___y_2742_ = v___y_2768_;
v___y_2743_ = v___y_2769_;
v___y_2744_ = v___y_2772_;
v___y_2745_ = v___y_2771_;
v___y_2746_ = v___y_2773_;
v___y_2747_ = v___y_2774_;
v___y_2748_ = v___y_2775_;
v___y_2749_ = v___x_2779_;
v___y_2750_ = v___y_2776_;
v___y_2751_ = v___x_2784_;
goto v___jp_2740_;
}
else
{
lean_object* v___x_2785_; 
lean_dec(v___y_2770_);
v___x_2785_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2741_ = v___y_2767_;
v___y_2742_ = v___y_2768_;
v___y_2743_ = v___y_2769_;
v___y_2744_ = v___y_2772_;
v___y_2745_ = v___y_2771_;
v___y_2746_ = v___y_2773_;
v___y_2747_ = v___y_2774_;
v___y_2748_ = v___y_2775_;
v___y_2749_ = v___x_2779_;
v___y_2750_ = v___y_2776_;
v___y_2751_ = v___x_2785_;
goto v___jp_2740_;
}
}
v___jp_2786_:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2800_ = l_Array_append___redArg(v___x_2550_, v___y_2799_);
lean_dec_ref(v___y_2799_);
lean_inc_n(v___y_2797_, 3);
v___x_2801_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2801_, 0, v___y_2797_);
lean_ctor_set(v___x_2801_, 1, v___x_2549_);
lean_ctor_set(v___x_2801_, 2, v___x_2800_);
v___x_2802_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__6));
v___x_2803_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2803_, 0, v___y_2797_);
lean_ctor_set(v___x_2803_, 1, v___x_2802_);
v___x_2804_ = l_Lean_Syntax_node6(v___y_2797_, v___y_2791_, v___y_2788_, v___y_2795_, v___y_2793_, v___x_2801_, v___x_2803_, v___y_2789_);
lean_inc(v___y_2794_);
v___x_2805_ = l_Lean_Syntax_node4(v___y_2797_, v___y_2787_, v___y_2790_, v___y_2794_, v___y_2794_, v___x_2804_);
v___y_2522_ = v___y_2792_;
v_stx_2523_ = v___x_2805_;
v___y_2524_ = v___y_2798_;
v___y_2525_ = v___y_2796_;
goto v___jp_2521_;
}
v___jp_2806_:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = l_Array_append___redArg(v___x_2550_, v___y_2819_);
lean_dec_ref(v___y_2819_);
lean_inc(v___y_2817_);
v___x_2821_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2821_, 0, v___y_2817_);
lean_ctor_set(v___x_2821_, 1, v___x_2549_);
lean_ctor_set(v___x_2821_, 2, v___x_2820_);
if (lean_obj_tag(v___y_2807_) == 1)
{
lean_object* v_val_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; 
lean_dec(v___x_2469_);
v_val_2822_ = lean_ctor_get(v___y_2807_, 0);
lean_inc(v_val_2822_);
lean_dec_ref_known(v___y_2807_, 1);
v___x_2823_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__12));
v___x_2824_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2823_);
v___x_2825_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___y_2817_, 4);
v___x_2826_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2826_, 0, v___y_2817_);
lean_ctor_set(v___x_2826_, 1, v___x_2825_);
v___x_2827_ = l_Array_append___redArg(v___x_2550_, v_val_2822_);
lean_dec(v_val_2822_);
v___x_2828_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2828_, 0, v___y_2817_);
lean_ctor_set(v___x_2828_, 1, v___x_2549_);
lean_ctor_set(v___x_2828_, 2, v___x_2827_);
v___x_2829_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_2830_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___y_2817_);
lean_ctor_set(v___x_2830_, 1, v___x_2829_);
v___x_2831_ = l_Lean_Syntax_node3(v___y_2817_, v___x_2824_, v___x_2826_, v___x_2828_, v___x_2830_);
v___x_2832_ = l_Array_mkArray1___redArg(v___x_2831_);
v___y_2787_ = v___y_2808_;
v___y_2788_ = v___y_2809_;
v___y_2789_ = v___y_2810_;
v___y_2790_ = v___y_2811_;
v___y_2791_ = v___y_2812_;
v___y_2792_ = v___y_2813_;
v___y_2793_ = v___x_2821_;
v___y_2794_ = v___y_2814_;
v___y_2795_ = v___y_2815_;
v___y_2796_ = v___y_2816_;
v___y_2797_ = v___y_2817_;
v___y_2798_ = v___y_2818_;
v___y_2799_ = v___x_2832_;
goto v___jp_2786_;
}
else
{
lean_object* v___x_2833_; 
lean_dec(v___y_2807_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2833_ = lean_mk_empty_array_with_capacity(v___x_2469_);
lean_dec(v___x_2469_);
v___y_2787_ = v___y_2808_;
v___y_2788_ = v___y_2809_;
v___y_2789_ = v___y_2810_;
v___y_2790_ = v___y_2811_;
v___y_2791_ = v___y_2812_;
v___y_2792_ = v___y_2813_;
v___y_2793_ = v___x_2821_;
v___y_2794_ = v___y_2814_;
v___y_2795_ = v___y_2815_;
v___y_2796_ = v___y_2816_;
v___y_2797_ = v___y_2817_;
v___y_2798_ = v___y_2818_;
v___y_2799_ = v___x_2833_;
goto v___jp_2786_;
}
}
v___jp_2834_:
{
lean_object* v___x_2848_; lean_object* v___x_2849_; 
v___x_2848_ = l_Array_append___redArg(v___x_2550_, v___y_2847_);
lean_dec_ref(v___y_2847_);
lean_inc(v___y_2845_);
v___x_2849_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2849_, 0, v___y_2845_);
lean_ctor_set(v___x_2849_, 1, v___x_2549_);
lean_ctor_set(v___x_2849_, 2, v___x_2848_);
if (lean_obj_tag(v___y_2840_) == 1)
{
lean_object* v_val_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; 
v_val_2850_ = lean_ctor_get(v___y_2840_, 0);
lean_inc(v_val_2850_);
lean_dec_ref_known(v___y_2840_, 1);
v___x_2851_ = l_Lean_SourceInfo_fromRef(v_val_2850_, v___x_2470_);
lean_dec(v_val_2850_);
v___x_2852_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_2853_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2851_);
lean_ctor_set(v___x_2853_, 1, v___x_2852_);
v___x_2854_ = l_Array_mkArray1___redArg(v___x_2853_);
v___y_2807_ = v___y_2835_;
v___y_2808_ = v___y_2836_;
v___y_2809_ = v___y_2837_;
v___y_2810_ = v___y_2838_;
v___y_2811_ = v___y_2839_;
v___y_2812_ = v___y_2841_;
v___y_2813_ = v___y_2842_;
v___y_2814_ = v___y_2843_;
v___y_2815_ = v___x_2849_;
v___y_2816_ = v___y_2844_;
v___y_2817_ = v___y_2845_;
v___y_2818_ = v___y_2846_;
v___y_2819_ = v___x_2854_;
goto v___jp_2806_;
}
else
{
lean_object* v___x_2855_; 
lean_dec(v___y_2840_);
v___x_2855_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2807_ = v___y_2835_;
v___y_2808_ = v___y_2836_;
v___y_2809_ = v___y_2837_;
v___y_2810_ = v___y_2838_;
v___y_2811_ = v___y_2839_;
v___y_2812_ = v___y_2841_;
v___y_2813_ = v___y_2842_;
v___y_2814_ = v___y_2843_;
v___y_2815_ = v___x_2849_;
v___y_2816_ = v___y_2844_;
v___y_2817_ = v___y_2845_;
v___y_2818_ = v___y_2846_;
v___y_2819_ = v___x_2855_;
goto v___jp_2806_;
}
}
v___jp_2856_:
{
if (v___y_2862_ == 0)
{
if (v_useReducible_2473_ == 0)
{
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
if (!lean_is_scalar(v___y_2859_))
{
lean_object* v_val_2872_; lean_object* v___x_2873_; 
v_val_2872_ = lean_ctor_get(v___y_2859_, 0);
lean_inc(v_val_2872_);
lean_dec_ref_known(v___y_2859_, 1);
lean_inc(v___y_2869_);
lean_inc_ref(v___y_2870_);
v___x_2873_ = lean_apply_9(v___f_2474_, v___y_2861_, v___y_2857_, v___y_2860_, v___y_2867_, v___y_2868_, v___y_2866_, v___y_2870_, v___y_2869_, lean_box(0));
if (lean_ptr_tag(v___x_2873_) == 0)
{
lean_object* v_a_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; 
v_a_2874_ = lean_ctor_get(v___x_2873_, 0);
lean_inc_n(v_a_2874_, 3);
lean_dec_ref_known(v___x_2873_, 1);
v___x_2875_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__7));
lean_inc_ref_n(v___x_2468_, 2);
lean_inc_ref_n(v___x_2467_, 2);
lean_inc_ref_n(v___x_2466_, 2);
v___x_2876_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2875_);
v___x_2877_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2877_, 0, v_a_2874_);
lean_ctor_set(v___x_2877_, 1, v___x_2475_);
v___x_2878_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2878_, 0, v_a_2874_);
lean_ctor_set(v___x_2878_, 1, v___x_2549_);
lean_ctor_set(v___x_2878_, 2, v___x_2550_);
v___x_2879_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__8));
v___x_2880_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2879_);
if (!lean_is_scalar(v___y_2871_))
{
lean_object* v_val_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; 
v_val_2882_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_val_2882_);
lean_dec_ref_known(v___y_2871_, 1);
v___x_2883_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___x_2884_ = lean_array_push(v___x_2883_, v_val_2882_);
v___y_2835_ = v___y_2858_;
v___y_2836_ = v___x_2876_;
v___y_2837_ = v___y_2863_;
v___y_2838_ = v_val_2872_;
v___y_2839_ = v___x_2877_;
v___y_2840_ = v___y_2864_;
v___y_2841_ = v___x_2880_;
v___y_2842_ = v___y_2865_;
v___y_2843_ = v___x_2878_;
v___y_2844_ = v___y_2869_;
v___y_2845_ = v_a_2874_;
v___y_2846_ = v___y_2870_;
v___y_2847_ = v___x_2884_;
goto v___jp_2834_;
}
else
{
lean_object* v___x_2881_; 
v___x_2881_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2835_ = v___y_2858_;
v___y_2836_ = v___x_2876_;
v___y_2837_ = v___y_2863_;
v___y_2838_ = v_val_2872_;
v___y_2839_ = v___x_2877_;
v___y_2840_ = v___y_2864_;
v___y_2841_ = v___x_2880_;
v___y_2842_ = v___y_2865_;
v___y_2843_ = v___x_2878_;
v___y_2844_ = v___y_2869_;
v___y_2845_ = v_a_2874_;
v___y_2846_ = v___y_2870_;
v___y_2847_ = v___x_2881_;
goto v___jp_2834_;
}
}
else
{
lean_object* v_a_2885_; uint8_t v_tag_2886_; 
lean_dec(v_val_2872_);
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec(v___y_2858_);
lean_dec_ref(v___x_2475_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_a_2885_ = lean_ctor_get(v___x_2873_, 0);
lean_inc(v_a_2885_);
lean_dec_ref_known(v___x_2873_, 1);
v_tag_2886_ = 1;
struct lean_results_1 _res = {v_a_2885_, v_tag_2886_};
return _res;
}
}
else
{
lean_dec(v___y_2871_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec(v___y_2858_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___y_2528_ = v___y_2865_;
v___y_2529_ = v___y_2861_;
v___y_2530_ = v___y_2857_;
v___y_2531_ = v___y_2860_;
v___y_2532_ = v___y_2867_;
v___y_2533_ = v___y_2868_;
v___y_2534_ = v___y_2866_;
v___y_2535_ = v___y_2870_;
v___y_2536_ = v___y_2869_;
goto v___jp_2527_;
}
}
else
{
lean_object* v___x_2887_; 
lean_inc(v___y_2869_);
lean_inc_ref(v___y_2870_);
v___x_2887_ = lean_apply_9(v___f_2474_, v___y_2861_, v___y_2857_, v___y_2860_, v___y_2867_, v___y_2868_, v___y_2866_, v___y_2870_, v___y_2869_, lean_box(0));
if (lean_ptr_tag(v___x_2887_) == 0)
{
lean_object* v_a_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
v_a_2888_ = lean_ctor_get(v___x_2887_, 0);
lean_inc_n(v_a_2888_, 3);
lean_dec_ref_known(v___x_2887_, 1);
v___x_2889_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2889_, 0, v_a_2888_);
lean_ctor_set(v___x_2889_, 1, v___x_2475_);
v___x_2890_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2890_, 0, v_a_2888_);
lean_ctor_set(v___x_2890_, 1, v___x_2549_);
lean_ctor_set(v___x_2890_, 2, v___x_2550_);
if (!lean_is_scalar(v___y_2871_))
{
lean_object* v_val_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; 
v_val_2892_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_val_2892_);
lean_dec_ref_known(v___y_2871_, 1);
v___x_2893_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___x_2894_ = lean_array_push(v___x_2893_, v_val_2892_);
v___y_2767_ = v___y_2863_;
v___y_2768_ = v___y_2858_;
v___y_2769_ = v_a_2888_;
v___y_2770_ = v___y_2864_;
v___y_2771_ = v___y_2859_;
v___y_2772_ = v___x_2890_;
v___y_2773_ = v___y_2865_;
v___y_2774_ = v___x_2889_;
v___y_2775_ = v___y_2869_;
v___y_2776_ = v___y_2870_;
v___y_2777_ = v___x_2894_;
goto v___jp_2766_;
}
else
{
lean_object* v___x_2891_; 
v___x_2891_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2767_ = v___y_2863_;
v___y_2768_ = v___y_2858_;
v___y_2769_ = v_a_2888_;
v___y_2770_ = v___y_2864_;
v___y_2771_ = v___y_2859_;
v___y_2772_ = v___x_2890_;
v___y_2773_ = v___y_2865_;
v___y_2774_ = v___x_2889_;
v___y_2775_ = v___y_2869_;
v___y_2776_ = v___y_2870_;
v___y_2777_ = v___x_2891_;
goto v___jp_2766_;
}
}
else
{
lean_object* v_a_2895_; uint8_t v_tag_2896_; 
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec_ref(v___x_2475_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_a_2895_ = lean_ctor_get(v___x_2887_, 0);
lean_inc(v_a_2895_);
lean_dec_ref_known(v___x_2887_, 1);
v_tag_2896_ = 1;
struct lean_results_1 _res = {v_a_2895_, v_tag_2896_};
return _res;
}
}
}
else
{
lean_dec(v___x_2472_);
if (v_useReducible_2473_ == 0)
{
lean_dec(v___x_2471_);
if (!lean_is_scalar(v___y_2859_))
{
lean_object* v_val_2897_; lean_object* v___x_2898_; 
v_val_2897_ = lean_ctor_get(v___y_2859_, 0);
lean_inc(v_val_2897_);
lean_dec_ref_known(v___y_2859_, 1);
lean_inc(v___y_2869_);
lean_inc_ref(v___y_2870_);
v___x_2898_ = lean_apply_9(v___f_2474_, v___y_2861_, v___y_2857_, v___y_2860_, v___y_2867_, v___y_2868_, v___y_2866_, v___y_2870_, v___y_2869_, lean_box(0));
if (lean_ptr_tag(v___x_2898_) == 0)
{
lean_object* v_a_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; 
v_a_2899_ = lean_ctor_get(v___x_2898_, 0);
lean_inc_n(v_a_2899_, 5);
lean_dec_ref_known(v___x_2898_, 1);
v___x_2900_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__7));
lean_inc_ref_n(v___x_2468_, 2);
lean_inc_ref_n(v___x_2467_, 2);
lean_inc_ref_n(v___x_2466_, 2);
v___x_2901_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2900_);
v___x_2902_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2902_, 0, v_a_2899_);
lean_ctor_set(v___x_2902_, 1, v___x_2475_);
v___x_2903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2903_, 0, v_a_2899_);
lean_ctor_set(v___x_2903_, 1, v___x_2549_);
lean_ctor_set(v___x_2903_, 2, v___x_2550_);
v___x_2904_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__9));
v___x_2905_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2905_, 0, v_a_2899_);
lean_ctor_set(v___x_2905_, 1, v___x_2904_);
v___x_2906_ = l_Lean_Syntax_node1(v_a_2899_, v___x_2549_, v___x_2905_);
v___x_2907_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__8));
v___x_2908_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2907_);
if (!lean_is_scalar(v___y_2871_))
{
lean_object* v_val_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; 
v_val_2910_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_val_2910_);
lean_dec_ref_known(v___y_2871_, 1);
v___x_2911_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___x_2912_ = lean_array_push(v___x_2911_, v_val_2910_);
v___y_2683_ = v___y_2858_;
v___y_2684_ = v_a_2899_;
v___y_2685_ = v_val_2897_;
v___y_2686_ = v___x_2906_;
v___y_2687_ = v___x_2901_;
v___y_2688_ = v___x_2908_;
v___y_2689_ = v___y_2863_;
v___y_2690_ = v___x_2903_;
v___y_2691_ = v___y_2864_;
v___y_2692_ = v___x_2902_;
v___y_2693_ = v___y_2865_;
v___y_2694_ = v___y_2869_;
v___y_2695_ = v___y_2870_;
v___y_2696_ = v___x_2912_;
goto v___jp_2682_;
}
else
{
lean_object* v___x_2909_; 
v___x_2909_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2683_ = v___y_2858_;
v___y_2684_ = v_a_2899_;
v___y_2685_ = v_val_2897_;
v___y_2686_ = v___x_2906_;
v___y_2687_ = v___x_2901_;
v___y_2688_ = v___x_2908_;
v___y_2689_ = v___y_2863_;
v___y_2690_ = v___x_2903_;
v___y_2691_ = v___y_2864_;
v___y_2692_ = v___x_2902_;
v___y_2693_ = v___y_2865_;
v___y_2694_ = v___y_2869_;
v___y_2695_ = v___y_2870_;
v___y_2696_ = v___x_2909_;
goto v___jp_2682_;
}
}
else
{
lean_object* v_a_2913_; uint8_t v_tag_2914_; 
lean_dec(v_val_2897_);
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec(v___y_2858_);
lean_dec_ref(v___x_2475_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_a_2913_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_a_2913_);
lean_dec_ref_known(v___x_2898_, 1);
v_tag_2914_ = 1;
struct lean_results_1 _res = {v_a_2913_, v_tag_2914_};
return _res;
}
}
else
{
lean_dec(v___y_2871_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec(v___y_2858_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___y_2528_ = v___y_2865_;
v___y_2529_ = v___y_2861_;
v___y_2530_ = v___y_2857_;
v___y_2531_ = v___y_2860_;
v___y_2532_ = v___y_2867_;
v___y_2533_ = v___y_2868_;
v___y_2534_ = v___y_2866_;
v___y_2535_ = v___y_2870_;
v___y_2536_ = v___y_2869_;
goto v___jp_2527_;
}
}
else
{
lean_object* v___x_2915_; 
lean_dec_ref(v___x_2475_);
lean_inc(v___y_2869_);
lean_inc_ref(v___y_2870_);
v___x_2915_ = lean_apply_9(v___f_2474_, v___y_2861_, v___y_2857_, v___y_2860_, v___y_2867_, v___y_2868_, v___y_2866_, v___y_2870_, v___y_2869_, lean_box(0));
if (lean_ptr_tag(v___x_2915_) == 0)
{
lean_object* v_a_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; 
v_a_2916_ = lean_ctor_get(v___x_2915_, 0);
lean_inc_n(v_a_2916_, 2);
lean_dec_ref_known(v___x_2915_, 1);
v___x_2917_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__10));
lean_inc_ref(v___x_2468_);
lean_inc_ref(v___x_2467_);
lean_inc_ref(v___x_2466_);
v___x_2918_ = l_Lean_Name_mkStr4(v___x_2466_, v___x_2467_, v___x_2468_, v___x_2917_);
v___x_2919_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__11));
v___x_2920_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2920_, 0, v_a_2916_);
lean_ctor_set(v___x_2920_, 1, v___x_2919_);
if (!lean_is_scalar(v___y_2871_))
{
lean_object* v_val_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v_val_2922_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_val_2922_);
lean_dec_ref_known(v___y_2871_, 1);
v___x_2923_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___x_2924_ = lean_array_push(v___x_2923_, v_val_2922_);
v___y_2613_ = v_a_2916_;
v___y_2614_ = v___y_2863_;
v___y_2615_ = v___y_2858_;
v___y_2616_ = v___y_2864_;
v___y_2617_ = v___y_2859_;
v___y_2618_ = v___y_2865_;
v___y_2619_ = v___x_2918_;
v___y_2620_ = v___y_2869_;
v___y_2621_ = v___x_2920_;
v___y_2622_ = v___y_2870_;
v___y_2623_ = v___x_2924_;
goto v___jp_2612_;
}
else
{
lean_object* v___x_2921_; 
v___x_2921_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_2613_ = v_a_2916_;
v___y_2614_ = v___y_2863_;
v___y_2615_ = v___y_2858_;
v___y_2616_ = v___y_2864_;
v___y_2617_ = v___y_2859_;
v___y_2618_ = v___y_2865_;
v___y_2619_ = v___x_2918_;
v___y_2620_ = v___y_2869_;
v___y_2621_ = v___x_2920_;
v___y_2622_ = v___y_2870_;
v___y_2623_ = v___x_2921_;
goto v___jp_2612_;
}
}
else
{
lean_object* v_a_2925_; uint8_t v_tag_2926_; 
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_a_2925_ = lean_ctor_get(v___x_2915_, 0);
lean_inc(v_a_2925_);
lean_dec_ref_known(v___x_2915_, 1);
v_tag_2926_ = 1;
struct lean_results_1 _res = {v_a_2925_, v_tag_2926_};
return _res;
}
}
}
}
v___jp_2927_:
{
lean_object* v___x_2944_; lean_object* v___x_2945_; uint8_t v___x_2946_; 
v___x_2944_ = lean_unsigned_to_nat(5u);
v___x_2945_ = l_Lean_Syntax_getArg(v___y_2934_, v___x_2944_);
lean_dec(v___y_2934_);
v___x_2946_ = l_Lean_Syntax_matchesNull(v___x_2945_, v___x_2469_);
if (v___x_2946_ == 0)
{
lean_object* v___x_2947_; lean_object* v___y_2948_; uint8_t v___y_2949_; 
lean_dec(v_args_2935_);
lean_dec(v___y_2931_);
lean_dec(v___y_2930_);
lean_dec(v___y_2929_);
lean_dec(v___y_2928_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2947_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v___x_2947_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_);
v___y_2948_ = _res.v0;
v___y_2949_ = _res.v1;
}
lean_dec(v___y_2941_);
lean_dec_ref(v___y_2940_);
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
if (v___y_2949_ == 0)
{
v___y_2522_ = v___y_2932_;
v_stx_2523_ = v___y_2948_;
v___y_2524_ = v___y_2942_;
v___y_2525_ = v___y_2943_;
goto v___jp_2521_;
}
else
{
uint8_t v_tag_2950_; 
lean_dec(v___y_2943_);
lean_dec_ref(v___y_2942_);
lean_dec_ref(v___y_2932_);
lean_dec(v_tk_2465_);
v_tag_2950_ = 1;
struct lean_results_1 _res = {v___y_2948_, v_tag_2950_};
return _res;
}
}
else
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Lean_Syntax_getOptional_x3f(v___y_2928_);
lean_dec(v___y_2928_);
if (!lean_is_scalar(v___x_2951_))
{
lean_object* v_val_2953_; lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2960_; 
v_val_2953_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_2960_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_2960_ == 0)
{
v___x_2955_ = v___x_2951_;
v_isShared_2956_ = v_isSharedCheck_2960_;
goto v_resetjp_2954_;
}
else
{
lean_inc(v_val_2953_);
lean_dec(v___x_2951_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2960_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v___x_2958_; 
if (v_isShared_2956_ == 0)
{
v___x_2958_ = v___x_2955_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v_val_2953_);
v___x_2958_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
v___y_2857_ = v___y_2937_;
v___y_2858_ = v_args_2935_;
v___y_2859_ = v___y_2931_;
v___y_2860_ = v___y_2938_;
v___y_2861_ = v___y_2936_;
v___y_2862_ = v___y_2933_;
v___y_2863_ = v___y_2929_;
v___y_2864_ = v___y_2930_;
v___y_2865_ = v___y_2932_;
v___y_2866_ = v___y_2941_;
v___y_2867_ = v___y_2939_;
v___y_2868_ = v___y_2940_;
v___y_2869_ = v___y_2943_;
v___y_2870_ = v___y_2942_;
v___y_2871_ = v___x_2958_;
goto v___jp_2856_;
}
}
}
else
{
lean_object* v___x_2952_; 
v___x_2952_ = lean_box(0);
v___y_2857_ = v___y_2937_;
v___y_2858_ = v_args_2935_;
v___y_2859_ = v___y_2931_;
v___y_2860_ = v___y_2938_;
v___y_2861_ = v___y_2936_;
v___y_2862_ = v___y_2933_;
v___y_2863_ = v___y_2929_;
v___y_2864_ = v___y_2930_;
v___y_2865_ = v___y_2932_;
v___y_2866_ = v___y_2941_;
v___y_2867_ = v___y_2939_;
v___y_2868_ = v___y_2940_;
v___y_2869_ = v___y_2943_;
v___y_2870_ = v___y_2942_;
v___y_2871_ = v___x_2952_;
goto v___jp_2856_;
}
}
}
v___jp_2961_:
{
lean_object* v___x_2977_; uint8_t v___x_2978_; 
v___x_2977_ = l_Lean_Syntax_getArg(v___y_2967_, v___x_2476_);
v___x_2978_ = l_Lean_Syntax_isNone(v___x_2977_);
if (v___x_2978_ == 0)
{
uint8_t v___x_2979_; 
lean_inc(v___x_2977_);
v___x_2979_ = l_Lean_Syntax_matchesNull(v___x_2977_, v___x_2477_);
if (v___x_2979_ == 0)
{
lean_object* v___x_2980_; lean_object* v___y_2981_; uint8_t v___y_2982_; 
lean_dec(v___x_2977_);
lean_dec(v_only_2968_);
lean_dec(v___y_2967_);
lean_dec(v___y_2964_);
lean_dec(v___y_2963_);
lean_dec(v___y_2962_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2980_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v___x_2980_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_);
v___y_2981_ = _res.v0;
v___y_2982_ = _res.v1;
}
lean_dec(v___y_2974_);
lean_dec_ref(v___y_2973_);
lean_dec(v___y_2972_);
lean_dec_ref(v___y_2971_);
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
if (v___y_2982_ == 0)
{
v___y_2522_ = v___y_2966_;
v_stx_2523_ = v___y_2981_;
v___y_2524_ = v___y_2975_;
v___y_2525_ = v___y_2976_;
goto v___jp_2521_;
}
else
{
uint8_t v_tag_2983_; 
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec_ref(v___y_2966_);
lean_dec(v_tk_2465_);
v_tag_2983_ = 1;
struct lean_results_1 _res = {v___y_2981_, v_tag_2983_};
return _res;
}
}
else
{
lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; 
v___x_2984_ = l_Lean_Syntax_getArg(v___x_2977_, v___x_2478_);
lean_dec(v___x_2478_);
lean_dec(v___x_2977_);
v___x_2985_ = l_Lean_Syntax_getArgs(v___x_2984_);
lean_dec(v___x_2984_);
v___x_2986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2986_, 0, v___x_2985_);
v___y_2928_ = v___y_2962_;
v___y_2929_ = v___y_2963_;
v___y_2930_ = v_only_2968_;
v___y_2931_ = v___y_2964_;
v___y_2932_ = v___y_2966_;
v___y_2933_ = v___y_2965_;
v___y_2934_ = v___y_2967_;
v_args_2935_ = v___x_2986_;
v___y_2936_ = v___y_2969_;
v___y_2937_ = v___y_2970_;
v___y_2938_ = v___y_2971_;
v___y_2939_ = v___y_2972_;
v___y_2940_ = v___y_2973_;
v___y_2941_ = v___y_2974_;
v___y_2942_ = v___y_2975_;
v___y_2943_ = v___y_2976_;
goto v___jp_2927_;
}
}
else
{
lean_object* v___x_2987_; 
lean_dec(v___x_2977_);
lean_dec(v___x_2478_);
v___x_2987_ = lean_box(0);
v___y_2928_ = v___y_2962_;
v___y_2929_ = v___y_2963_;
v___y_2930_ = v_only_2968_;
v___y_2931_ = v___y_2964_;
v___y_2932_ = v___y_2966_;
v___y_2933_ = v___y_2965_;
v___y_2934_ = v___y_2967_;
v_args_2935_ = v___x_2987_;
v___y_2936_ = v___y_2969_;
v___y_2937_ = v___y_2970_;
v___y_2938_ = v___y_2971_;
v___y_2939_ = v___y_2972_;
v___y_2940_ = v___y_2973_;
v___y_2941_ = v___y_2974_;
v___y_2942_ = v___y_2975_;
v___y_2943_ = v___y_2976_;
goto v___jp_2927_;
}
}
v___jp_2988_:
{
lean_object* v_usedTheorems_2993_; lean_object* v___x_2994_; lean_object* v___y_2995_; uint8_t v___y_2996_; 
v_usedTheorems_2993_ = lean_ctor_get(v___y_2991_, 0);
v___x_2994_ = l_Lean_Syntax_unsetTrailing(v___y_2989_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_mkSimpOnly(v___x_2994_, v_usedTheorems_2993_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_);
v___y_2995_ = _res.v0;
v___y_2996_ = _res.v1;
}
if (v___y_2996_ == 0)
{
uint8_t v___x_2997_; 
lean_inc(v___y_2995_);
v___x_2997_ = l_Lean_Syntax_isOfKind(v___y_2995_, v___x_2547_);
lean_dec(v___x_2547_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; lean_object* v___y_2999_; uint8_t v___y_3000_; 
lean_inc(v_ref_2543_);
lean_dec(v___y_2995_);
lean_dec(v___y_2992_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_2998_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v___x_2998_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_);
v___y_2999_ = _res.v0;
v___y_3000_ = _res.v1;
}
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
if (v___y_3000_ == 0)
{
v___y_2505_ = v___y_2991_;
v_stx_2506_ = v___y_2999_;
v___y_2507_ = v___y_2497_;
v_ref_2508_ = v_ref_2543_;
v___y_2509_ = v___y_2498_;
goto v___jp_2504_;
}
else
{
uint8_t v_tag_3001_; 
lean_dec_ref(v___y_2991_);
lean_dec(v_ref_2543_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v_tk_2465_);
v_tag_3001_ = 1;
struct lean_results_1 _res = {v___y_2999_, v_tag_3001_};
return _res;
}
}
else
{
lean_object* v___x_3002_; uint8_t v___x_3003_; 
v___x_3002_ = l_Lean_Syntax_getArg(v___y_2995_, v___x_2478_);
lean_inc(v___x_3002_);
v___x_3003_ = l_Lean_Syntax_isOfKind(v___x_3002_, v___x_2479_);
if (v___x_3003_ == 0)
{
lean_object* v___x_3004_; lean_object* v___y_3005_; uint8_t v___y_3006_; 
lean_inc(v_ref_2543_);
lean_dec(v___x_3002_);
lean_dec(v___y_2995_);
lean_dec(v___y_2992_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_3004_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v___x_3004_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_);
v___y_3005_ = _res.v0;
v___y_3006_ = _res.v1;
}
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
if (v___y_3006_ == 0)
{
v___y_2505_ = v___y_2991_;
v_stx_2506_ = v___y_3005_;
v___y_2507_ = v___y_2497_;
v_ref_2508_ = v_ref_2543_;
v___y_2509_ = v___y_2498_;
goto v___jp_2504_;
}
else
{
uint8_t v_tag_3007_; 
lean_dec_ref(v___y_2991_);
lean_dec(v_ref_2543_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v_tk_2465_);
v_tag_3007_ = 1;
struct lean_results_1 _res = {v___y_3005_, v_tag_3007_};
return _res;
}
}
else
{
lean_object* v___x_3008_; lean_object* v___x_3009_; uint8_t v___x_3010_; 
v___x_3008_ = l_Lean_Syntax_getArg(v___y_2995_, v___x_2480_);
lean_dec(v___x_2480_);
v___x_3009_ = l_Lean_Syntax_getArg(v___y_2995_, v___x_2477_);
v___x_3010_ = l_Lean_Syntax_isNone(v___x_3009_);
if (v___x_3010_ == 0)
{
uint8_t v___x_3011_; 
lean_inc(v___x_3009_);
v___x_3011_ = l_Lean_Syntax_matchesNull(v___x_3009_, v___x_2478_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3012_; lean_object* v___y_3013_; uint8_t v___y_3014_; 
lean_inc(v_ref_2543_);
lean_dec(v___x_3009_);
lean_dec(v___x_3008_);
lean_dec(v___x_3002_);
lean_dec(v___y_2995_);
lean_dec(v___y_2992_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
v___x_3012_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__12);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v___x_3012_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_);
v___y_3013_ = _res.v0;
v___y_3014_ = _res.v1;
}
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
if (v___y_3014_ == 0)
{
v___y_2505_ = v___y_2991_;
v_stx_2506_ = v___y_3013_;
v___y_2507_ = v___y_2497_;
v_ref_2508_ = v_ref_2543_;
v___y_2509_ = v___y_2498_;
goto v___jp_2504_;
}
else
{
uint8_t v_tag_3015_; 
lean_dec_ref(v___y_2991_);
lean_dec(v_ref_2543_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v_tk_2465_);
v_tag_3015_ = 1;
struct lean_results_1 _res = {v___y_3013_, v_tag_3015_};
return _res;
}
}
else
{
lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___x_3016_ = l_Lean_Syntax_getArg(v___x_3009_, v___x_2469_);
lean_dec(v___x_3009_);
v___x_3017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3017_, 0, v___x_3016_);
v___y_2962_ = v___x_3008_;
v___y_2963_ = v___x_3002_;
v___y_2964_ = v___y_2992_;
v___y_2965_ = v___y_2990_;
v___y_2966_ = v___y_2991_;
v___y_2967_ = v___y_2995_;
v_only_2968_ = v___x_3017_;
v___y_2969_ = v___y_2491_;
v___y_2970_ = v___y_2492_;
v___y_2971_ = v___y_2493_;
v___y_2972_ = v___y_2494_;
v___y_2973_ = v___y_2495_;
v___y_2974_ = v___y_2496_;
v___y_2975_ = v___y_2497_;
v___y_2976_ = v___y_2498_;
goto v___jp_2961_;
}
}
else
{
lean_object* v___x_3018_; 
lean_dec(v___x_3009_);
v___x_3018_ = lean_box(0);
v___y_2962_ = v___x_3008_;
v___y_2963_ = v___x_3002_;
v___y_2964_ = v___y_2992_;
v___y_2965_ = v___y_2990_;
v___y_2966_ = v___y_2991_;
v___y_2967_ = v___y_2995_;
v_only_2968_ = v___x_3018_;
v___y_2969_ = v___y_2491_;
v___y_2970_ = v___y_2492_;
v___y_2971_ = v___y_2493_;
v___y_2972_ = v___y_2494_;
v___y_2973_ = v___y_2495_;
v___y_2974_ = v___y_2496_;
v___y_2975_ = v___y_2497_;
v___y_2976_ = v___y_2498_;
goto v___jp_2961_;
}
}
}
}
else
{
uint8_t v_tag_3019_; 
lean_dec(v___y_2992_);
lean_dec_ref(v___y_2991_);
lean_dec(v___x_2547_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_tag_3019_ = 1;
struct lean_results_1 _res = {v___y_2995_, v_tag_3019_};
return _res;
}
}
v___jp_3020_:
{
if (!lean_is_scalar(v_usingArg_2481_))
{
lean_object* v_val_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3032_; 
v_val_3024_ = lean_ctor_get(v_usingArg_2481_, 0);
v_isSharedCheck_3032_ = !lean_is_exclusive(v_usingArg_2481_);
if (v_isSharedCheck_3032_ == 0)
{
v___x_3026_ = v_usingArg_2481_;
v_isShared_3027_ = v_isSharedCheck_3032_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_val_3024_);
lean_dec(v_usingArg_2481_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3032_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v___x_3028_; lean_object* v___x_3030_; 
v___x_3028_ = l_Lean_Syntax_unsetTrailing(v_val_3024_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 0, v___x_3028_);
v___x_3030_ = v___x_3026_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v___x_3028_);
v___x_3030_ = v_reuseFailAlloc_3031_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
v___y_2989_ = v___y_3021_;
v___y_2990_ = v___y_3023_;
v___y_2991_ = v___y_3022_;
v___y_2992_ = v___x_3030_;
goto v___jp_2988_;
}
}
}
else
{
v___y_2989_ = v___y_3021_;
v___y_2990_ = v___y_3023_;
v___y_2991_ = v___y_3022_;
v___y_2992_ = v_usingArg_2481_;
goto v___jp_2988_;
}
}
v___jp_3033_:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___f_3044_; lean_object* v___y_3045_; uint8_t v___y_3046_; 
v___x_3039_ = l_Lean_Meta_Simp_Context_setFailIfUnchanged(v___y_3038_, v___x_2544_);
v___x_3040_ = lean_box(v___x_2470_);
v___x_3041_ = lean_box(v___x_2544_);
v___x_3042_ = lean_box(v_useReducible_2473_);
v___x_3043_ = lean_box(v___x_2483_);
lean_inc_ref(v___x_2468_);
lean_inc_ref(v___x_2467_);
lean_inc_ref(v___x_2466_);
lean_inc_ref(v___f_2474_);
lean_inc(v___x_2478_);
lean_inc_ref(v___x_2475_);
lean_inc(v_usingArg_2481_);
lean_inc(v___x_2469_);
lean_inc(v_tk_2465_);
lean_inc(v___x_2480_);
v___f_3044_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__6___boxed), 30, 20);
lean_closure_set(v___f_3044_, 0, v___x_2480_);
lean_closure_set(v___f_3044_, 1, v_tk_2465_);
lean_closure_set(v___f_3044_, 2, v___x_2549_);
lean_closure_set(v___f_3044_, 3, v___x_2469_);
lean_closure_set(v___f_3044_, 4, v___x_3039_);
lean_closure_set(v___f_3044_, 5, v___y_3034_);
lean_closure_set(v___f_3044_, 6, v___x_3040_);
lean_closure_set(v___f_3044_, 7, v_usingArg_2481_);
lean_closure_set(v___f_3044_, 8, v___x_2475_);
lean_closure_set(v___f_3044_, 9, v___x_3041_);
lean_closure_set(v___f_3044_, 10, v___x_3042_);
lean_closure_set(v___f_3044_, 11, v___x_3043_);
lean_closure_set(v___f_3044_, 12, v___x_2478_);
lean_closure_set(v___f_3044_, 13, v___f_2474_);
lean_closure_set(v___f_3044_, 14, v___x_2466_);
lean_closure_set(v___f_3044_, 15, v___x_2467_);
lean_closure_set(v___f_3044_, 16, v___x_2468_);
lean_closure_set(v___f_3044_, 17, v___f_2484_);
lean_closure_set(v___f_3044_, 18, v___y_2541_);
lean_closure_set(v___f_3044_, 19, v_usingTk_x3f_2485_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Simp_DischargeWrapper_with___redArg(v___y_3035_, v___f_3044_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_);
v___y_3045_ = _res.v0;
v___y_3046_ = _res.v1;
}
lean_dec(v___y_3035_);
if (v___y_3046_ == 0)
{
lean_object* v___x_3047_; lean_object* v___x_3048_; uint8_t v___x_3049_; 
v___x_3047_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2497_);
v___x_3048_ = l_Lean_Elab_Tactic_tactic_simp_trace;
v___x_3049_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1_spec__3(v___x_3047_, v___x_3048_);
lean_dec_ref(v___x_3047_);
if (v___x_3049_ == 0)
{
if (!lean_is_scalar(v_squeeze_2486_))
{
v___y_3021_ = v___y_3036_;
v___y_3022_ = v___y_3045_;
v___y_3023_ = v___y_3037_;
goto v___jp_3020_;
}
else
{
lean_dec(v___y_3036_);
lean_dec(v___x_2547_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
lean_dec(v_usingArg_2481_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v___y_2501_ = v___y_3045_;
goto v___jp_2500_;
}
}
else
{
v___y_3021_ = v___y_3036_;
v___y_3022_ = v___y_3045_;
v___y_3023_ = v___y_3037_;
goto v___jp_3020_;
}
}
else
{
uint8_t v_tag_3050_; 
lean_dec(v___y_3036_);
lean_dec(v___x_2547_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
lean_dec(v_usingArg_2481_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_tag_3050_ = 1;
struct lean_results_1 _res = {v___y_3045_, v_tag_3050_};
return _res;
}
}
v___jp_3051_:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; uint8_t v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___y_3065_; uint8_t v___y_3066_; 
v___x_3055_ = l_Array_append___redArg(v___x_2550_, v___y_3054_);
lean_dec_ref(v___y_3054_);
lean_inc_n(v___x_2545_, 2);
v___x_3056_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3056_, 0, v___x_2545_);
lean_ctor_set(v___x_3056_, 1, v___x_2549_);
lean_ctor_set(v___x_3056_, 2, v___x_3055_);
v___x_3057_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3057_, 0, v___x_2545_);
lean_ctor_set(v___x_3057_, 1, v___x_2549_);
lean_ctor_set(v___x_3057_, 2, v___x_2550_);
lean_inc(v___x_2547_);
v___x_3058_ = l_Lean_Syntax_node6(v___x_2545_, v___x_2547_, v___x_2548_, v___x_2482_, v___y_3053_, v___y_3052_, v___x_3056_, v___x_3057_);
v___x_3059_ = 0;
v___x_3060_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__13));
v___x_3061_ = lean_box(v___x_2544_);
v___x_3062_ = lean_box(v___x_3059_);
v___x_3063_ = lean_box(v___x_2544_);
lean_inc(v___x_3058_);
v___x_3064_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_mkSimpContext___boxed), 14, 5);
lean_closure_set(v___x_3064_, 0, v___x_3058_);
lean_closure_set(v___x_3064_, 1, v___x_3061_);
lean_closure_set(v___x_3064_, 2, v___x_3062_);
lean_closure_set(v___x_3064_, 3, v___x_3063_);
lean_closure_set(v___x_3064_, 4, v___x_3060_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withMainContext___redArg(v___x_3064_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_);
v___y_3065_ = _res.v0;
v___y_3066_ = _res.v1;
}
if (v___y_3066_ == 0)
{
if (!lean_is_scalar(v_unfold_2487_))
{
lean_object* v_ctx_3070_; lean_object* v_simprocs_3071_; lean_object* v_dischargeWrapper_3072_; lean_object* v___x_3073_; 
v_ctx_3070_ = lean_ctor_get(v___y_3065_, 0);
lean_inc_ref(v_ctx_3070_);
v_simprocs_3071_ = lean_ctor_get(v___y_3065_, 1);
lean_inc_ref(v_simprocs_3071_);
v_dischargeWrapper_3072_ = lean_ctor_get(v___y_3065_, 2);
lean_inc(v_dischargeWrapper_3072_);
lean_dec(v___y_3065_);
v___x_3073_ = l_Lean_Meta_Simp_Context_setAutoUnfold(v_ctx_3070_);
v___y_3034_ = v_simprocs_3071_;
v___y_3035_ = v_dischargeWrapper_3072_;
v___y_3036_ = v___x_3058_;
v___y_3037_ = v___x_2483_;
v___y_3038_ = v___x_3073_;
goto v___jp_3033_;
}
else
{
lean_object* v_ctx_3067_; lean_object* v_simprocs_3068_; lean_object* v_dischargeWrapper_3069_; 
v_ctx_3067_ = lean_ctor_get(v___y_3065_, 0);
lean_inc_ref(v_ctx_3067_);
v_simprocs_3068_ = lean_ctor_get(v___y_3065_, 1);
lean_inc_ref(v_simprocs_3068_);
v_dischargeWrapper_3069_ = lean_ctor_get(v___y_3065_, 2);
lean_inc(v_dischargeWrapper_3069_);
lean_dec(v___y_3065_);
v___y_3034_ = v_simprocs_3068_;
v___y_3035_ = v_dischargeWrapper_3069_;
v___y_3036_ = v___x_3058_;
v___y_3037_ = v___x_2544_;
v___y_3038_ = v_ctx_3067_;
goto v___jp_3033_;
}
}
else
{
uint8_t v_tag_3074_; 
lean_dec(v___x_3058_);
lean_dec(v___x_2547_);
lean_dec(v___y_2541_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
lean_dec(v_usingTk_x3f_2485_);
lean_dec_ref(v___f_2484_);
lean_dec(v_usingArg_2481_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_tag_3074_ = 1;
struct lean_results_1 _res = {v___y_3065_, v_tag_3074_};
return _res;
}
}
v___jp_3075_:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
v___x_3078_ = l_Array_append___redArg(v___x_2550_, v___y_3077_);
lean_dec_ref(v___y_3077_);
lean_inc(v___x_2545_);
v___x_3079_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3079_, 0, v___x_2545_);
lean_ctor_set(v___x_3079_, 1, v___x_2549_);
lean_ctor_set(v___x_3079_, 2, v___x_3078_);
if (lean_obj_tag(v_args_2488_) == 1)
{
lean_object* v_val_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; 
v_val_3080_ = lean_ctor_get(v_args_2488_, 0);
v___x_3081_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___x_2545_, 3);
v___x_3082_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3082_, 0, v___x_2545_);
lean_ctor_set(v___x_3082_, 1, v___x_3081_);
v___x_3083_ = l_Array_append___redArg(v___x_2550_, v_val_3080_);
v___x_3084_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3084_, 0, v___x_2545_);
lean_ctor_set(v___x_3084_, 1, v___x_2549_);
lean_ctor_set(v___x_3084_, 2, v___x_3083_);
v___x_3085_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_3086_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3086_, 0, v___x_2545_);
lean_ctor_set(v___x_3086_, 1, v___x_3085_);
v___x_3087_ = l_Array_mkArray3___redArg(v___x_3082_, v___x_3084_, v___x_3086_);
v___y_3052_ = v___x_3079_;
v___y_3053_ = v___y_3076_;
v___y_3054_ = v___x_3087_;
goto v___jp_3051_;
}
else
{
lean_object* v___x_3088_; 
v___x_3088_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_3052_ = v___x_3079_;
v___y_3053_ = v___y_3076_;
v___y_3054_ = v___x_3088_;
goto v___jp_3051_;
}
}
v___jp_3089_:
{
lean_object* v___x_3091_; lean_object* v___x_3092_; 
v___x_3091_ = l_Array_append___redArg(v___x_2550_, v___y_3090_);
lean_dec_ref(v___y_3090_);
lean_inc(v___x_2545_);
v___x_3092_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3092_, 0, v___x_2545_);
lean_ctor_set(v___x_3092_, 1, v___x_2549_);
lean_ctor_set(v___x_3092_, 2, v___x_3091_);
if (lean_obj_tag(v_only_2489_) == 1)
{
lean_object* v_val_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v_val_3093_ = lean_ctor_get(v_only_2489_, 0);
v___x_3094_ = l_Lean_SourceInfo_fromRef(v_val_3093_, v___x_2470_);
v___x_3095_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_3096_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3096_, 0, v___x_3094_);
lean_ctor_set(v___x_3096_, 1, v___x_3095_);
v___x_3097_ = l_Array_mkArray1___redArg(v___x_3096_);
v___y_3076_ = v___x_3092_;
v___y_3077_ = v___x_3097_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3098_; 
v___x_3098_ = lean_mk_empty_array_with_capacity(v___x_2469_);
v___y_3076_ = v___x_3092_;
v___y_3077_ = v___x_3098_;
goto v___jp_3075_;
}
}
}
else
{
uint8_t v_tag_3103_; 
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
lean_dec(v___y_2490_);
lean_dec(v_usingTk_x3f_2485_);
lean_dec_ref(v___f_2484_);
lean_dec(v___x_2482_);
lean_dec(v_usingArg_2481_);
lean_dec(v___x_2480_);
lean_dec(v___x_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___f_2474_);
lean_dec(v___x_2472_);
lean_dec(v___x_2471_);
lean_dec(v___x_2469_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v___x_2466_);
lean_dec(v_tk_2465_);
v_tag_3103_ = 1;
struct lean_results_1 _res = {v___y_2541_, v_tag_3103_};
return _res;
}
v___jp_2500_:
{
lean_object* v_diag_2502_; uint8_t v_tag_2503_; 
v_diag_2502_ = lean_ctor_get(v___y_2501_, 1);
lean_inc_ref(v_diag_2502_);
lean_dec_ref(v___y_2501_);
v_tag_2503_ = 0;
struct lean_results_1 _res = {v_diag_2502_, v_tag_2503_};
return _res;
}
v___jp_2504_:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; lean_object* v___x_2517_; lean_object* v___y_2518_; uint8_t v___y_2519_; 
v___x_2510_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa___closed__3));
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2510_);
lean_ctor_set(v___x_2511_, 1, v_stx_2506_);
v___x_2512_ = lean_box(0);
v___x_2513_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2513_, 0, v___x_2511_);
lean_ctor_set(v___x_2513_, 1, v___x_2512_);
lean_ctor_set(v___x_2513_, 2, v___x_2512_);
lean_ctor_set(v___x_2513_, 3, v___x_2512_);
lean_ctor_set(v___x_2513_, 4, v___x_2512_);
lean_ctor_set(v___x_2513_, 5, v___x_2512_);
v___x_2514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2514_, 0, v_ref_2508_);
v___x_2515_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__0));
v___x_2516_ = 4;
v___x_2517_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v_tk_2465_, v___x_2513_, v___x_2514_, v___x_2515_, v___x_2512_, v___x_2516_, v___x_2517_, v___y_2507_, v___y_2509_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2507_);
if (v___y_2519_ == 0)
{
lean_dec(v___y_2518_);
v___y_2501_ = v___y_2505_;
goto v___jp_2500_;
}
else
{
uint8_t v_tag_2520_; 
lean_dec_ref(v___y_2505_);
v_tag_2520_ = 1;
struct lean_results_1 _res = {v___y_2518_, v_tag_2520_};
return _res;
}
}
v___jp_2521_:
{
lean_object* v_ref_2526_; 
v_ref_2526_ = lean_ctor_get(v___y_2524_, 2);
lean_inc(v_ref_2526_);
v___y_2505_ = v___y_2522_;
v_stx_2506_ = v_stx_2523_;
v___y_2507_ = v___y_2524_;
v_ref_2508_ = v_ref_2526_;
v___y_2509_ = v___y_2525_;
goto v___jp_2504_;
}
v___jp_2527_:
{
lean_object* v___x_2537_; lean_object* v___y_2538_; uint8_t v___y_2539_; 
v___x_2537_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__4, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__4_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__8(v___x_2537_, v___y_2529_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_);
v___y_2538_ = _res.v0;
v___y_2539_ = _res.v1;
}
lean_dec(v___y_2534_);
lean_dec_ref(v___y_2533_);
lean_dec(v___y_2532_);
lean_dec_ref(v___y_2531_);
lean_dec(v___y_2530_);
lean_dec_ref(v___y_2529_);
if (v___y_2539_ == 0)
{
v___y_2522_ = v___y_2528_;
v_stx_2523_ = v___y_2538_;
v___y_2524_ = v___y_2535_;
v___y_2525_ = v___y_2536_;
goto v___jp_2521_;
}
else
{
uint8_t v_tag_2540_; 
lean_dec(v___y_2536_);
lean_dec_ref(v___y_2535_);
lean_dec_ref(v___y_2528_);
lean_dec(v_tk_2465_);
v_tag_2540_ = 1;
struct lean_results_1 _res = {v___y_2538_, v_tag_2540_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___boxed(lean_object** _args){
lean_object* v_tk_3104_ = _args[0];
lean_object* v___x_3105_ = _args[1];
lean_object* v___x_3106_ = _args[2];
lean_object* v___x_3107_ = _args[3];
lean_object* v___x_3108_ = _args[4];
lean_object* v___x_3109_ = _args[5];
lean_object* v___x_3110_ = _args[6];
lean_object* v___x_3111_ = _args[7];
lean_object* v_useReducible_3112_ = _args[8];
lean_object* v___f_3113_ = _args[9];
lean_object* v___x_3114_ = _args[10];
lean_object* v___x_3115_ = _args[11];
lean_object* v___x_3116_ = _args[12];
lean_object* v___x_3117_ = _args[13];
lean_object* v___x_3118_ = _args[14];
lean_object* v___x_3119_ = _args[15];
lean_object* v_usingArg_3120_ = _args[16];
lean_object* v___x_3121_ = _args[17];
lean_object* v___x_3122_ = _args[18];
lean_object* v___f_3123_ = _args[19];
lean_object* v_usingTk_x3f_3124_ = _args[20];
lean_object* v_squeeze_3125_ = _args[21];
lean_object* v_unfold_3126_ = _args[22];
lean_object* v_args_3127_ = _args[23];
lean_object* v_only_3128_ = _args[24];
lean_object* v___y_3129_ = _args[25];
lean_object* v___y_3130_ = _args[26];
lean_object* v___y_3131_ = _args[27];
lean_object* v___y_3132_ = _args[28];
lean_object* v___y_3133_ = _args[29];
lean_object* v___y_3134_ = _args[30];
lean_object* v___y_3135_ = _args[31];
lean_object* v___y_3136_ = _args[32];
lean_object* v___y_3137_ = _args[33];
lean_object* v___y_3138_ = _args[34];
_start:
{
uint8_t v___x_86996__boxed_3139_; uint8_t v_useReducible_boxed_3140_; uint8_t v___x_87007__boxed_3141_; lean_object* v_res_3142_; 
v___x_86996__boxed_3139_ = lean_unbox(v___x_3109_);
v_useReducible_boxed_3140_ = lean_unbox(v_useReducible_3112_);
v___x_87007__boxed_3141_ = lean_unbox(v___x_3122_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7(v_tk_3104_, v___x_3105_, v___x_3106_, v___x_3107_, v___x_3108_, v___x_86996__boxed_3139_, v___x_3110_, v___x_3111_, v_useReducible_boxed_3140_, v___f_3113_, v___x_3114_, v___x_3115_, v___x_3116_, v___x_3117_, v___x_3118_, v___x_3119_, v_usingArg_3120_, v___x_3121_, v___x_87007__boxed_3141_, v___f_3123_, v_usingTk_x3f_3124_, v_squeeze_3125_, v_unfold_3126_, v_args_3127_, v_only_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_);
v_res_3142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3142_, 0, _res.v0);
}
lean_dec(v_only_3128_);
lean_dec(v_args_3127_);
lean_dec(v_unfold_3126_);
lean_dec(v_squeeze_3125_);
lean_dec(v___x_3118_);
lean_dec(v___x_3116_);
lean_dec(v___x_3115_);
return v_res_3142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore(uint8_t v_useReducible_3168_, lean_object* v_stx_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_){
_start:
{
lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; uint8_t v___x_3184_; 
v___x_3179_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn___closed__5_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4_));
v___x_3180_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__0));
v___x_3181_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_logUnnecessarySimpa_spec__0_spec__0_spec__1___redArg___lam__0___closed__1));
v___x_3182_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__1));
v___x_3183_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2));
lean_inc(v_stx_3169_);
v___x_3184_ = l_Lean_Syntax_isOfKind(v_stx_3169_, v___x_3183_);
if (v___x_3184_ == 0)
{
lean_dec(v_stx_3169_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___f_3187_; lean_object* v___x_3188_; lean_object* v_tk_3189_; lean_object* v___x_3190_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v___y_3202_; uint8_t v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3232_; lean_object* v___y_3233_; uint8_t v___y_3234_; lean_object* v___y_3235_; lean_object* v___y_3236_; lean_object* v___y_3237_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v___y_3240_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v___y_3243_; lean_object* v_usingTk_x3f_3244_; lean_object* v_usingArg_3245_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3261_; lean_object* v___y_3262_; lean_object* v___y_3263_; lean_object* v___y_3264_; lean_object* v___y_3265_; lean_object* v___y_3266_; uint8_t v___y_3267_; lean_object* v___y_3268_; lean_object* v___y_3269_; lean_object* v___y_3270_; lean_object* v___y_3271_; lean_object* v___y_3272_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; lean_object* v_args_3277_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; uint8_t v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v_only_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3326_; lean_object* v___y_3327_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v_unfold_3336_; lean_object* v_squeeze_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___x_3376_; uint8_t v___x_3377_; 
v___f_3187_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__3));
v___x_3188_ = lean_unsigned_to_nat(0u);
v_tk_3189_ = l_Lean_Syntax_getArg(v_stx_3169_, v___x_3188_);
v___x_3190_ = lean_unsigned_to_nat(1u);
v___x_3376_ = l_Lean_Syntax_getArg(v_stx_3169_, v___x_3190_);
v___x_3377_ = l_Lean_Syntax_isNone(v___x_3376_);
if (v___x_3377_ == 0)
{
uint8_t v___x_3378_; 
lean_inc(v___x_3376_);
v___x_3378_ = l_Lean_Syntax_matchesNull(v___x_3376_, v___x_3190_);
if (v___x_3378_ == 0)
{
lean_dec(v___x_3376_);
lean_dec(v_tk_3189_);
lean_dec(v_stx_3169_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_squeeze_3381_; lean_object* v___x_3382_; 
v_squeeze_3381_ = l_Lean_Syntax_getArg(v___x_3376_, v___x_3188_);
lean_dec(v___x_3376_);
v___x_3382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3382_, 0, v_squeeze_3381_);
v_squeeze_3358_ = v___x_3382_;
v___y_3359_ = v_a_3170_;
v___y_3360_ = v_a_3171_;
v___y_3361_ = v_a_3172_;
v___y_3362_ = v_a_3173_;
v___y_3363_ = v_a_3174_;
v___y_3364_ = v_a_3175_;
v___y_3365_ = v_a_3176_;
v___y_3366_ = v_a_3177_;
goto v___jp_3357_;
}
}
else
{
lean_object* v___x_3383_; 
lean_dec(v___x_3376_);
v___x_3383_ = lean_box(0);
v_squeeze_3358_ = v___x_3383_;
v___y_3359_ = v_a_3170_;
v___y_3360_ = v_a_3171_;
v___y_3361_ = v_a_3172_;
v___y_3362_ = v_a_3173_;
v___y_3363_ = v_a_3174_;
v___y_3364_ = v_a_3175_;
v___y_3365_ = v_a_3176_;
v___y_3366_ = v_a_3177_;
goto v___jp_3357_;
}
v___jp_3191_:
{
lean_object* v___x_3214_; lean_object* v___f_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___f_3219_; lean_object* v___x_3220_; 
v___x_3214_ = lean_box(v___x_3184_);
lean_inc(v___y_3213_);
lean_inc(v___y_3211_);
lean_inc(v___y_3200_);
lean_inc(v___y_3206_);
lean_inc(v___y_3198_);
lean_inc(v___y_3197_);
v___f_3215_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___boxed), 21, 11);
lean_closure_set(v___f_3215_, 0, v___y_3197_);
lean_closure_set(v___f_3215_, 1, v___y_3198_);
lean_closure_set(v___f_3215_, 2, v___x_3179_);
lean_closure_set(v___f_3215_, 3, v___x_3180_);
lean_closure_set(v___f_3215_, 4, v___x_3181_);
lean_closure_set(v___f_3215_, 5, v___y_3206_);
lean_closure_set(v___f_3215_, 6, v___x_3188_);
lean_closure_set(v___f_3215_, 7, v___y_3200_);
lean_closure_set(v___f_3215_, 8, v___y_3211_);
lean_closure_set(v___f_3215_, 9, v___x_3214_);
lean_closure_set(v___f_3215_, 10, v___y_3213_);
v___x_3216_ = lean_box(v___x_3184_);
v___x_3217_ = lean_box(v_useReducible_3168_);
v___x_3218_ = lean_box(v___y_3203_);
lean_inc(v___y_3205_);
lean_inc(v___y_3204_);
v___f_3219_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___boxed), 35, 26);
lean_closure_set(v___f_3219_, 0, v_tk_3189_);
lean_closure_set(v___f_3219_, 1, v___x_3179_);
lean_closure_set(v___f_3219_, 2, v___x_3180_);
lean_closure_set(v___f_3219_, 3, v___x_3181_);
lean_closure_set(v___f_3219_, 4, v___x_3188_);
lean_closure_set(v___f_3219_, 5, v___x_3216_);
lean_closure_set(v___f_3219_, 6, v___y_3204_);
lean_closure_set(v___f_3219_, 7, v___x_3183_);
lean_closure_set(v___f_3219_, 8, v___x_3217_);
lean_closure_set(v___f_3219_, 9, v___f_3187_);
lean_closure_set(v___f_3219_, 10, v___x_3182_);
lean_closure_set(v___f_3219_, 11, v___y_3208_);
lean_closure_set(v___f_3219_, 12, v___y_3202_);
lean_closure_set(v___f_3219_, 13, v___x_3190_);
lean_closure_set(v___f_3219_, 14, v___y_3205_);
lean_closure_set(v___f_3219_, 15, v___y_3199_);
lean_closure_set(v___f_3219_, 16, v___y_3209_);
lean_closure_set(v___f_3219_, 17, v___y_3206_);
lean_closure_set(v___f_3219_, 18, v___x_3218_);
lean_closure_set(v___f_3219_, 19, v___f_3215_);
lean_closure_set(v___f_3219_, 20, v___y_3195_);
lean_closure_set(v___f_3219_, 21, v___y_3197_);
lean_closure_set(v___f_3219_, 22, v___y_3198_);
lean_closure_set(v___f_3219_, 23, v___y_3200_);
lean_closure_set(v___f_3219_, 24, v___y_3211_);
lean_closure_set(v___f_3219_, 25, v___y_3213_);
v___x_3220_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withSimpDiagnostics___boxed), 10, 1);
lean_closure_set(v___x_3220_, 0, v___f_3219_);
return l_Lean_Elab_Tactic_focus___redArg(v___x_3220_, v___y_3201_, v___y_3196_, v___y_3207_, v___y_3212_, v___y_3210_, v___y_3192_, v___y_3193_, v___y_3194_);
}
v___jp_3223_:
{
lean_object* v___x_3246_; 
v___x_3246_ = l_Lean_Syntax_getOptional_x3f(v___y_3242_);
lean_dec(v___y_3242_);
if (!lean_is_scalar(v___x_3246_))
{
lean_object* v_val_3248_; lean_object* v___x_3250_; uint8_t v_isShared_3251_; uint8_t v_isSharedCheck_3255_; 
v_val_3248_ = lean_ctor_get(v___x_3246_, 0);
v_isSharedCheck_3255_ = !lean_is_exclusive(v___x_3246_);
if (v_isSharedCheck_3255_ == 0)
{
v___x_3250_ = v___x_3246_;
v_isShared_3251_ = v_isSharedCheck_3255_;
goto v_resetjp_3249_;
}
else
{
lean_inc(v_val_3248_);
lean_dec(v___x_3246_);
v___x_3250_ = lean_box(0);
v_isShared_3251_ = v_isSharedCheck_3255_;
goto v_resetjp_3249_;
}
v_resetjp_3249_:
{
lean_object* v___x_3253_; 
if (v_isShared_3251_ == 0)
{
v___x_3253_ = v___x_3250_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v_val_3248_);
v___x_3253_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
v___y_3192_ = v___y_3224_;
v___y_3193_ = v___y_3225_;
v___y_3194_ = v___y_3226_;
v___y_3195_ = v_usingTk_x3f_3244_;
v___y_3196_ = v___y_3227_;
v___y_3197_ = v___y_3228_;
v___y_3198_ = v___y_3229_;
v___y_3199_ = v___y_3230_;
v___y_3200_ = v___y_3231_;
v___y_3201_ = v___y_3232_;
v___y_3202_ = v___y_3233_;
v___y_3203_ = v___y_3234_;
v___y_3204_ = v___y_3236_;
v___y_3205_ = v___y_3235_;
v___y_3206_ = v___y_3237_;
v___y_3207_ = v___y_3238_;
v___y_3208_ = v___y_3239_;
v___y_3209_ = v_usingArg_3245_;
v___y_3210_ = v___y_3240_;
v___y_3211_ = v___y_3241_;
v___y_3212_ = v___y_3243_;
v___y_3213_ = v___x_3253_;
goto v___jp_3191_;
}
}
}
else
{
lean_object* v___x_3247_; 
v___x_3247_ = lean_box(0);
v___y_3192_ = v___y_3224_;
v___y_3193_ = v___y_3225_;
v___y_3194_ = v___y_3226_;
v___y_3195_ = v_usingTk_x3f_3244_;
v___y_3196_ = v___y_3227_;
v___y_3197_ = v___y_3228_;
v___y_3198_ = v___y_3229_;
v___y_3199_ = v___y_3230_;
v___y_3200_ = v___y_3231_;
v___y_3201_ = v___y_3232_;
v___y_3202_ = v___y_3233_;
v___y_3203_ = v___y_3234_;
v___y_3204_ = v___y_3236_;
v___y_3205_ = v___y_3235_;
v___y_3206_ = v___y_3237_;
v___y_3207_ = v___y_3238_;
v___y_3208_ = v___y_3239_;
v___y_3209_ = v_usingArg_3245_;
v___y_3210_ = v___y_3240_;
v___y_3211_ = v___y_3241_;
v___y_3212_ = v___y_3243_;
v___y_3213_ = v___x_3247_;
goto v___jp_3191_;
}
}
v___jp_3256_:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; uint8_t v___x_3280_; 
v___x_3278_ = lean_unsigned_to_nat(4u);
v___x_3279_ = l_Lean_Syntax_getArg(v___y_3274_, v___x_3278_);
lean_dec(v___y_3274_);
v___x_3280_ = l_Lean_Syntax_isNone(v___x_3279_);
if (v___x_3280_ == 0)
{
uint8_t v___x_3281_; 
lean_inc(v___x_3279_);
v___x_3281_ = l_Lean_Syntax_matchesNull(v___x_3279_, v___y_3264_);
lean_dec(v___y_3264_);
if (v___x_3281_ == 0)
{
lean_dec(v___x_3279_);
lean_dec(v_args_3277_);
lean_dec(v___y_3275_);
lean_dec(v___y_3273_);
lean_dec(v___y_3270_);
lean_dec(v___y_3266_);
lean_dec(v___y_3263_);
lean_dec(v___y_3262_);
lean_dec(v___y_3261_);
lean_dec(v_tk_3189_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_usingTk_x3f_3284_; lean_object* v_usingArg_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; 
v_usingTk_x3f_3284_ = l_Lean_Syntax_getArg(v___x_3279_, v___x_3188_);
v_usingArg_3285_ = l_Lean_Syntax_getArg(v___x_3279_, v___x_3190_);
lean_dec(v___x_3279_);
v___x_3286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3286_, 0, v_usingTk_x3f_3284_);
v___x_3287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3287_, 0, v_usingArg_3285_);
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v___y_3226_ = v___y_3259_;
v___y_3227_ = v___y_3260_;
v___y_3228_ = v___y_3261_;
v___y_3229_ = v___y_3262_;
v___y_3230_ = v___y_3263_;
v___y_3231_ = v_args_3277_;
v___y_3232_ = v___y_3265_;
v___y_3233_ = v___y_3266_;
v___y_3234_ = v___y_3267_;
v___y_3235_ = v___y_3268_;
v___y_3236_ = v___y_3269_;
v___y_3237_ = v___y_3270_;
v___y_3238_ = v___y_3271_;
v___y_3239_ = v___x_3278_;
v___y_3240_ = v___y_3272_;
v___y_3241_ = v___y_3273_;
v___y_3242_ = v___y_3275_;
v___y_3243_ = v___y_3276_;
v_usingTk_x3f_3244_ = v___x_3286_;
v_usingArg_3245_ = v___x_3287_;
goto v___jp_3223_;
}
}
else
{
lean_object* v___x_3288_; 
lean_dec(v___x_3279_);
lean_dec(v___y_3264_);
v___x_3288_ = lean_box(0);
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v___y_3226_ = v___y_3259_;
v___y_3227_ = v___y_3260_;
v___y_3228_ = v___y_3261_;
v___y_3229_ = v___y_3262_;
v___y_3230_ = v___y_3263_;
v___y_3231_ = v_args_3277_;
v___y_3232_ = v___y_3265_;
v___y_3233_ = v___y_3266_;
v___y_3234_ = v___y_3267_;
v___y_3235_ = v___y_3268_;
v___y_3236_ = v___y_3269_;
v___y_3237_ = v___y_3270_;
v___y_3238_ = v___y_3271_;
v___y_3239_ = v___x_3278_;
v___y_3240_ = v___y_3272_;
v___y_3241_ = v___y_3273_;
v___y_3242_ = v___y_3275_;
v___y_3243_ = v___y_3276_;
v_usingTk_x3f_3244_ = v___x_3288_;
v_usingArg_3245_ = v___x_3288_;
goto v___jp_3223_;
}
}
v___jp_3289_:
{
lean_object* v___x_3311_; uint8_t v___x_3312_; 
v___x_3311_ = l_Lean_Syntax_getArg(v___y_3299_, v___y_3301_);
lean_dec(v___y_3301_);
v___x_3312_ = l_Lean_Syntax_isNone(v___x_3311_);
if (v___x_3312_ == 0)
{
uint8_t v___x_3313_; 
lean_inc(v___x_3311_);
v___x_3313_ = l_Lean_Syntax_matchesNull(v___x_3311_, v___x_3190_);
if (v___x_3313_ == 0)
{
lean_dec(v___x_3311_);
lean_dec(v_only_3302_);
lean_dec(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3290_);
lean_dec(v_tk_3189_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3316_; lean_object* v___x_3317_; uint8_t v___x_3318_; 
v___x_3316_ = l_Lean_Syntax_getArg(v___x_3311_, v___x_3188_);
lean_dec(v___x_3311_);
v___x_3317_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4));
lean_inc(v___x_3316_);
v___x_3318_ = l_Lean_Syntax_isOfKind(v___x_3316_, v___x_3317_);
if (v___x_3318_ == 0)
{
lean_dec(v___x_3316_);
lean_dec(v_only_3302_);
lean_dec(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3290_);
lean_dec(v_tk_3189_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3321_; lean_object* v_args_3322_; lean_object* v___x_3323_; 
v___x_3321_ = l_Lean_Syntax_getArg(v___x_3316_, v___x_3190_);
lean_dec(v___x_3316_);
v_args_3322_ = l_Lean_Syntax_getArgs(v___x_3321_);
lean_dec(v___x_3321_);
v___x_3323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3323_, 0, v_args_3322_);
v___y_3257_ = v___y_3308_;
v___y_3258_ = v___y_3309_;
v___y_3259_ = v___y_3310_;
v___y_3260_ = v___y_3304_;
v___y_3261_ = v___y_3293_;
v___y_3262_ = v___y_3292_;
v___y_3263_ = v___y_3291_;
v___y_3264_ = v___y_3300_;
v___y_3265_ = v___y_3303_;
v___y_3266_ = v___y_3295_;
v___y_3267_ = v___y_3294_;
v___y_3268_ = v___y_3297_;
v___y_3269_ = v___y_3296_;
v___y_3270_ = v___y_3290_;
v___y_3271_ = v___y_3305_;
v___y_3272_ = v___y_3307_;
v___y_3273_ = v_only_3302_;
v___y_3274_ = v___y_3299_;
v___y_3275_ = v___y_3298_;
v___y_3276_ = v___y_3306_;
v_args_3277_ = v___x_3323_;
goto v___jp_3256_;
}
}
}
else
{
lean_object* v___x_3324_; 
lean_dec(v___x_3311_);
v___x_3324_ = lean_box(0);
v___y_3257_ = v___y_3308_;
v___y_3258_ = v___y_3309_;
v___y_3259_ = v___y_3310_;
v___y_3260_ = v___y_3304_;
v___y_3261_ = v___y_3293_;
v___y_3262_ = v___y_3292_;
v___y_3263_ = v___y_3291_;
v___y_3264_ = v___y_3300_;
v___y_3265_ = v___y_3303_;
v___y_3266_ = v___y_3295_;
v___y_3267_ = v___y_3294_;
v___y_3268_ = v___y_3297_;
v___y_3269_ = v___y_3296_;
v___y_3270_ = v___y_3290_;
v___y_3271_ = v___y_3305_;
v___y_3272_ = v___y_3307_;
v___y_3273_ = v_only_3302_;
v___y_3274_ = v___y_3299_;
v___y_3275_ = v___y_3298_;
v___y_3276_ = v___y_3306_;
v_args_3277_ = v___x_3324_;
goto v___jp_3256_;
}
}
v___jp_3325_:
{
lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; uint8_t v___x_3340_; 
v___x_3337_ = lean_unsigned_to_nat(3u);
v___x_3338_ = l_Lean_Syntax_getArg(v_stx_3169_, v___x_3337_);
lean_dec(v_stx_3169_);
v___x_3339_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6));
lean_inc(v___x_3338_);
v___x_3340_ = l_Lean_Syntax_isOfKind(v___x_3338_, v___x_3339_);
if (v___x_3340_ == 0)
{
lean_dec(v___x_3338_);
lean_dec(v_unfold_3336_);
lean_dec(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec(v_tk_3189_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3343_; lean_object* v___x_3344_; uint8_t v___x_3345_; 
v___x_3343_ = l_Lean_Syntax_getArg(v___x_3338_, v___x_3188_);
v___x_3344_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8));
lean_inc(v___x_3343_);
v___x_3345_ = l_Lean_Syntax_isOfKind(v___x_3343_, v___x_3344_);
if (v___x_3345_ == 0)
{
lean_dec(v___x_3343_);
lean_dec(v___x_3338_);
lean_dec(v_unfold_3336_);
lean_dec(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec(v_tk_3189_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3348_; lean_object* v___x_3349_; uint8_t v___x_3350_; 
v___x_3348_ = l_Lean_Syntax_getArg(v___x_3338_, v___x_3190_);
v___x_3349_ = l_Lean_Syntax_getArg(v___x_3338_, v___y_3333_);
v___x_3350_ = l_Lean_Syntax_isNone(v___x_3349_);
if (v___x_3350_ == 0)
{
uint8_t v___x_3351_; 
lean_inc(v___x_3349_);
v___x_3351_ = l_Lean_Syntax_matchesNull(v___x_3349_, v___x_3190_);
if (v___x_3351_ == 0)
{
lean_dec(v___x_3349_);
lean_dec(v___x_3348_);
lean_dec(v___x_3343_);
lean_dec(v___x_3338_);
lean_dec(v_unfold_3336_);
lean_dec(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec(v_tk_3189_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_only_3354_; lean_object* v___x_3355_; 
v_only_3354_ = l_Lean_Syntax_getArg(v___x_3349_, v___x_3188_);
lean_dec(v___x_3349_);
v___x_3355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3355_, 0, v_only_3354_);
lean_inc(v___y_3333_);
v___y_3290_ = v___x_3343_;
v___y_3291_ = v___y_3333_;
v___y_3292_ = v_unfold_3336_;
v___y_3293_ = v___y_3332_;
v___y_3294_ = v___x_3340_;
v___y_3295_ = v___x_3337_;
v___y_3296_ = v___x_3339_;
v___y_3297_ = v___x_3344_;
v___y_3298_ = v___x_3348_;
v___y_3299_ = v___x_3338_;
v___y_3300_ = v___y_3333_;
v___y_3301_ = v___x_3337_;
v_only_3302_ = v___x_3355_;
v___y_3303_ = v___y_3334_;
v___y_3304_ = v___y_3335_;
v___y_3305_ = v___y_3328_;
v___y_3306_ = v___y_3329_;
v___y_3307_ = v___y_3331_;
v___y_3308_ = v___y_3330_;
v___y_3309_ = v___y_3327_;
v___y_3310_ = v___y_3326_;
goto v___jp_3289_;
}
}
else
{
lean_object* v___x_3356_; 
lean_dec(v___x_3349_);
v___x_3356_ = lean_box(0);
lean_inc(v___y_3333_);
v___y_3290_ = v___x_3343_;
v___y_3291_ = v___y_3333_;
v___y_3292_ = v_unfold_3336_;
v___y_3293_ = v___y_3332_;
v___y_3294_ = v___x_3340_;
v___y_3295_ = v___x_3337_;
v___y_3296_ = v___x_3339_;
v___y_3297_ = v___x_3344_;
v___y_3298_ = v___x_3348_;
v___y_3299_ = v___x_3338_;
v___y_3300_ = v___y_3333_;
v___y_3301_ = v___x_3337_;
v_only_3302_ = v___x_3356_;
v___y_3303_ = v___y_3334_;
v___y_3304_ = v___y_3335_;
v___y_3305_ = v___y_3328_;
v___y_3306_ = v___y_3329_;
v___y_3307_ = v___y_3331_;
v___y_3308_ = v___y_3330_;
v___y_3309_ = v___y_3327_;
v___y_3310_ = v___y_3326_;
goto v___jp_3289_;
}
}
}
}
v___jp_3357_:
{
lean_object* v___x_3367_; lean_object* v___x_3368_; uint8_t v___x_3369_; 
v___x_3367_ = lean_unsigned_to_nat(2u);
v___x_3368_ = l_Lean_Syntax_getArg(v_stx_3169_, v___x_3367_);
v___x_3369_ = l_Lean_Syntax_isNone(v___x_3368_);
if (v___x_3369_ == 0)
{
uint8_t v___x_3370_; 
lean_inc(v___x_3368_);
v___x_3370_ = l_Lean_Syntax_matchesNull(v___x_3368_, v___x_3190_);
if (v___x_3370_ == 0)
{
lean_dec(v___x_3368_);
lean_dec(v_squeeze_3358_);
lean_dec(v_tk_3189_);
lean_dec(v_stx_3169_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_unfold_3373_; lean_object* v___x_3374_; 
v_unfold_3373_ = l_Lean_Syntax_getArg(v___x_3368_, v___x_3188_);
lean_dec(v___x_3368_);
v___x_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3374_, 0, v_unfold_3373_);
v___y_3326_ = v___y_3366_;
v___y_3327_ = v___y_3365_;
v___y_3328_ = v___y_3361_;
v___y_3329_ = v___y_3362_;
v___y_3330_ = v___y_3364_;
v___y_3331_ = v___y_3363_;
v___y_3332_ = v_squeeze_3358_;
v___y_3333_ = v___x_3367_;
v___y_3334_ = v___y_3359_;
v___y_3335_ = v___y_3360_;
v_unfold_3336_ = v___x_3374_;
goto v___jp_3325_;
}
}
else
{
lean_object* v___x_3375_; 
lean_dec(v___x_3368_);
v___x_3375_ = lean_box(0);
v___y_3326_ = v___y_3366_;
v___y_3327_ = v___y_3365_;
v___y_3328_ = v___y_3361_;
v___y_3329_ = v___y_3362_;
v___y_3330_ = v___y_3364_;
v___y_3331_ = v___y_3363_;
v___y_3332_ = v_squeeze_3358_;
v___y_3333_ = v___x_3367_;
v___y_3334_ = v___y_3359_;
v___y_3335_ = v___y_3360_;
v_unfold_3336_ = v___x_3375_;
goto v___jp_3325_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___boxed(lean_object* v_useReducible_3384_, lean_object* v_stx_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_){
_start:
{
uint8_t v_useReducible_boxed_3395_; lean_object* v_res_3396_; 
v_useReducible_boxed_3395_ = lean_unbox(v_useReducible_3384_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore(v_useReducible_boxed_3395_, v_stx_3385_, v_a_3386_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_, v_a_3391_, v_a_3392_, v_a_3393_);
v_res_3396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3396_, 0, _res.v0);
}
lean_dec(v_a_3393_);
lean_dec_ref(v_a_3392_);
lean_dec(v_a_3391_);
lean_dec_ref(v_a_3390_);
lean_dec(v_a_3389_);
lean_dec_ref(v_a_3388_);
lean_dec(v_a_3387_);
lean_dec_ref(v_a_3386_);
return v_res_3396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1(lean_object* v_mvarId_3397_, lean_object* v_val_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___redArg(v_mvarId_3397_, v_val_3398_, v___y_3404_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1___boxed(lean_object* v_mvarId_3410_, lean_object* v_val_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_){
_start:
{
lean_object* v_res_3421_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1(v_mvarId_3410_, v_val_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
v_res_3421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3421_, 0, _res.v0);
}
lean_dec(v___y_3419_);
lean_dec_ref(v___y_3418_);
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
return v_res_3421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3(lean_object* v_o_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___redArg(v_o_3422_, v___y_3430_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3___boxed(lean_object* v_o_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_){
_start:
{
lean_object* v_res_3444_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__2_spec__3(v_o_3434_, v___y_3435_, v___y_3436_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_);
v_res_3444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3444_, 0, _res.v0);
}
lean_dec(v___y_3442_);
lean_dec_ref(v___y_3441_);
lean_dec(v___y_3440_);
lean_dec_ref(v___y_3439_);
lean_dec(v___y_3438_);
lean_dec_ref(v___y_3437_);
lean_dec(v___y_3436_);
lean_dec_ref(v___y_3435_);
return v_res_3444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5(lean_object* v_00_u03b1_3445_, lean_object* v_msg_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___redArg(v_msg_3446_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5___boxed(lean_object* v_00_u03b1_3458_, lean_object* v_msg_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_){
_start:
{
lean_object* v_res_3469_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__5(v_00_u03b1_3458_, v_msg_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_);
v_res_3469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3469_, 0, _res.v0);
}
lean_dec(v___y_3467_);
lean_dec_ref(v___y_3466_);
lean_dec(v___y_3465_);
lean_dec_ref(v___y_3464_);
lean_dec(v___y_3463_);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3461_);
lean_dec_ref(v___y_3460_);
return v_res_3469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7(lean_object* v_00_u03b1_3470_, lean_object* v_x_3471_, lean_object* v_mkInfoTree_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___redArg(v_x_3471_, v_mkInfoTree_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7___boxed(lean_object* v_00_u03b1_3484_, lean_object* v_x_3485_, lean_object* v_mkInfoTree_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_){
_start:
{
lean_object* v_res_3496_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__7(v_00_u03b1_3484_, v_x_3485_, v_mkInfoTree_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_);
v_res_3496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3496_, 0, _res.v0);
}
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec_ref(v___y_3489_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
return v_res_3496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1(lean_object* v_00_u03b2_3497_, lean_object* v_x_3498_, lean_object* v_x_3499_, lean_object* v_x_3500_){
_start:
{
lean_object* v___x_3501_; 
v___x_3501_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1___redArg(v_x_3498_, v_x_3499_, v_x_3500_);
return v___x_3501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5(lean_object* v_00_u03b2_3502_, lean_object* v_x_3503_, size_t v_x_3504_, size_t v_x_3505_, lean_object* v_x_3506_, lean_object* v_x_3507_){
_start:
{
lean_object* v___x_3508_; 
v___x_3508_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___redArg(v_x_3503_, v_x_3504_, v_x_3505_, v_x_3506_, v_x_3507_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5___boxed(lean_object* v_00_u03b2_3509_, lean_object* v_x_3510_, lean_object* v_x_3511_, lean_object* v_x_3512_, lean_object* v_x_3513_, lean_object* v_x_3514_){
_start:
{
size_t v_x_88998__boxed_3515_; size_t v_x_88999__boxed_3516_; lean_object* v_res_3517_; 
v_x_88998__boxed_3515_ = lean_unbox_usize(v_x_3511_);
lean_dec(v_x_3511_);
v_x_88999__boxed_3516_ = lean_unbox_usize(v_x_3512_);
lean_dec(v_x_3512_);
v_res_3517_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5(v_00_u03b2_3509_, v_x_3510_, v_x_88998__boxed_3515_, v_x_88999__boxed_3516_, v_x_3513_, v_x_3514_);
return v_res_3517_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10(lean_object* v_00_u03b2_3518_, lean_object* v_m_3519_, lean_object* v_a_3520_){
_start:
{
uint8_t v___x_3521_; 
v___x_3521_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___redArg(v_m_3519_, v_a_3520_);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10___boxed(lean_object* v_00_u03b2_3522_, lean_object* v_m_3523_, lean_object* v_a_3524_){
_start:
{
uint8_t v_res_3525_; lean_object* v_r_3526_; 
v_res_3525_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10(v_00_u03b2_3522_, v_m_3523_, v_a_3524_);
lean_dec_ref(v_a_3524_);
lean_dec_ref(v_m_3523_);
v_r_3526_ = lean_box(v_res_3525_);
return v_r_3526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11(lean_object* v_00_u03b2_3527_, lean_object* v_m_3528_, lean_object* v_a_3529_, lean_object* v_b_3530_){
_start:
{
lean_object* v___x_3531_; 
v___x_3531_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11___redArg(v_m_3528_, v_a_3529_, v_b_3530_);
return v___x_3531_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19(lean_object* v_mvarId_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___redArg(v_mvarId_3532_, v___y_3533_, v___y_3539_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19___boxed(lean_object* v_mvarId_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_){
_start:
{
lean_object* v_res_3556_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__19(v_mvarId_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_, v___y_3553_, v___y_3554_);
v_res_3556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3556_, 0, _res.v0);
}
lean_dec(v___y_3554_);
lean_dec_ref(v___y_3553_);
lean_dec(v___y_3552_);
lean_dec_ref(v___y_3551_);
lean_dec(v___y_3550_);
lean_dec_ref(v___y_3549_);
lean_dec(v___y_3548_);
lean_dec_ref(v___y_3547_);
lean_dec(v_mvarId_3545_);
return v_res_3556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20(lean_object* v_mvarId_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___redArg(v_mvarId_3557_, v___y_3558_, v___y_3564_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20___boxed(lean_object* v_mvarId_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
lean_object* v_res_3581_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visitMVar___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__12_spec__20(v_mvarId_3570_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_);
v_res_3581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3581_, 0, _res.v0);
}
lean_dec(v___y_3579_);
lean_dec_ref(v___y_3578_);
lean_dec(v___y_3577_);
lean_dec_ref(v___y_3576_);
lean_dec(v___y_3575_);
lean_dec_ref(v___y_3574_);
lean_dec(v___y_3573_);
lean_dec_ref(v___y_3572_);
lean_dec(v_mvarId_3570_);
return v_res_3581_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11(lean_object* v_00_u03b2_3582_, lean_object* v_n_3583_, lean_object* v_k_3584_, lean_object* v_v_3585_){
_start:
{
lean_object* v___x_3586_; 
v___x_3586_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11___redArg(v_n_3583_, v_k_3584_, v_v_3585_);
return v___x_3586_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12(lean_object* v_00_u03b2_3587_, size_t v_depth_3588_, lean_object* v_keys_3589_, lean_object* v_vals_3590_, lean_object* v_heq_3591_, lean_object* v_i_3592_, lean_object* v_entries_3593_){
_start:
{
lean_object* v___x_3594_; 
v___x_3594_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___redArg(v_depth_3588_, v_keys_3589_, v_vals_3590_, v_i_3592_, v_entries_3593_);
return v___x_3594_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12___boxed(lean_object* v_00_u03b2_3595_, lean_object* v_depth_3596_, lean_object* v_keys_3597_, lean_object* v_vals_3598_, lean_object* v_heq_3599_, lean_object* v_i_3600_, lean_object* v_entries_3601_){
_start:
{
size_t v_depth_boxed_3602_; lean_object* v_res_3603_; 
v_depth_boxed_3602_ = lean_unbox_usize(v_depth_3596_);
lean_dec(v_depth_3596_);
v_res_3603_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__12(v_00_u03b2_3595_, v_depth_boxed_3602_, v_keys_3597_, v_vals_3598_, v_heq_3599_, v_i_3600_, v_entries_3601_);
lean_dec_ref(v_vals_3598_);
lean_dec_ref(v_keys_3597_);
return v_res_3603_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15(lean_object* v_00_u03b2_3604_, lean_object* v_a_3605_, lean_object* v_x_3606_){
_start:
{
uint8_t v___x_3607_; 
v___x_3607_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___redArg(v_a_3605_, v_x_3606_);
return v___x_3607_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15___boxed(lean_object* v_00_u03b2_3608_, lean_object* v_a_3609_, lean_object* v_x_3610_){
_start:
{
uint8_t v_res_3611_; lean_object* v_r_3612_; 
v_res_3611_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__10_spec__15(v_00_u03b2_3608_, v_a_3609_, v_x_3610_);
lean_dec(v_x_3610_);
lean_dec_ref(v_a_3609_);
v_r_3612_ = lean_box(v_res_3611_);
return v_r_3612_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17(lean_object* v_00_u03b2_3613_, lean_object* v_data_3614_){
_start:
{
lean_object* v___x_3615_; 
v___x_3615_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17___redArg(v_data_3614_);
return v___x_3615_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11_spec__13(lean_object* v_00_u03b2_3616_, lean_object* v_x_3617_, lean_object* v_x_3618_, lean_object* v_x_3619_, lean_object* v_x_3620_){
_start:
{
lean_object* v___x_3621_; 
v___x_3621_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__1_spec__1_spec__5_spec__11_spec__13___redArg(v_x_3617_, v_x_3618_, v_x_3619_, v_x_3620_);
return v___x_3621_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19(lean_object* v_00_u03b2_3622_, lean_object* v_i_3623_, lean_object* v_source_3624_, lean_object* v_target_3625_){
_start:
{
lean_object* v___x_3626_; 
v___x_3626_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19___redArg(v_i_3623_, v_source_3624_, v_target_3625_);
return v___x_3626_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19_spec__23(lean_object* v_00_u03b2_3627_, lean_object* v_x_3628_, lean_object* v_x_3629_){
_start:
{
lean_object* v___x_3630_; 
v___x_3630_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Util_OccursCheck_0__Lean_occursCheck_visit___at___00Lean_occursCheck___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__4_spec__6_spec__11_spec__17_spec__19_spec__23___redArg(v_x_3628_, v_x_3629_);
return v___x_3630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Simpa_evalSimpa(lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_, lean_object* v_a_3634_, lean_object* v_a_3635_, lean_object* v_a_3636_, lean_object* v_a_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_){
_start:
{
uint8_t v___x_3641_; 
v___x_3641_ = 1;
return l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore(v___x_3641_, v_a_3631_, v_a_3632_, v_a_3633_, v_a_3634_, v_a_3635_, v_a_3636_, v_a_3637_, v_a_3638_, v_a_3639_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpa___boxed(lean_object* v_a_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_, lean_object* v_a_3650_, lean_object* v_a_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_){
_start:
{
lean_object* v_res_3654_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Simpa_evalSimpa(v_a_3644_, v_a_3645_, v_a_3646_, v_a_3647_, v_a_3648_, v_a_3649_, v_a_3650_, v_a_3651_, v_a_3652_);
v_res_3654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3654_, 0, _res.v0);
}
lean_dec(v_a_3652_);
lean_dec_ref(v_a_3651_);
lean_dec(v_a_3650_);
lean_dec_ref(v_a_3649_);
lean_dec(v_a_3648_);
lean_dec_ref(v_a_3647_);
lean_dec(v_a_3646_);
lean_dec_ref(v_a_3645_);
return v_res_3654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1(){
_start:
{
lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3664_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_3665_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2));
v___x_3666_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2));
v___x_3667_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Simpa_evalSimpa___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3664_, v___x_3665_, v___x_3666_, v___x_3667_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___boxed(lean_object* v_a_3670_){
_start:
{
lean_object* v_res_3671_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1();
v_res_3671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3671_, 0, _res.v0);
}
return v_res_3671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3(){
_start:
{
lean_object* v___x_3698_; lean_object* v___x_3699_; 
v___x_3698_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___closed__2));
v___x_3699_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3698_, v___x_3699_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___boxed(lean_object* v_a_3702_){
_start:
{
lean_object* v_res_3703_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3();
v_res_3703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3703_, 0, _res.v0);
}
return v_res_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0(lean_object* v_x_3706_){
_start:
{
lean_object* v___x_3707_; 
v___x_3707_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0));
return v___x_3707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___boxed(lean_object* v_x_3708_){
_start:
{
lean_object* v_res_3709_; 
v_res_3709_ = l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0(v_x_3708_);
lean_dec(v_x_3708_);
return v_res_3709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang(lean_object* v_stx_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_){
_start:
{
lean_object* v___y_3732_; lean_object* v___y_3733_; lean_object* v___y_3734_; lean_object* v___y_3735_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; uint8_t v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___x_3763_; uint8_t v___x_3764_; 
v___x_3763_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0));
lean_inc(v_stx_3721_);
v___x_3764_ = l_Lean_Syntax_isOfKind(v_stx_3721_, v___x_3763_);
if (v___x_3764_ == 0)
{
lean_dec(v_stx_3721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3767_; lean_object* v___y_3769_; lean_object* v___y_3770_; lean_object* v___y_3771_; lean_object* v___y_3772_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; uint8_t v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; lean_object* v___y_3785_; lean_object* v___y_3786_; lean_object* v___y_3787_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v___y_3812_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3817_; uint8_t v___y_3818_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3838_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___y_3847_; uint8_t v___y_3848_; lean_object* v___y_3849_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v___y_3872_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; uint8_t v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v_tk_3894_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v___y_3906_; lean_object* v___y_3907_; lean_object* v___y_3908_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3931_; lean_object* v___y_3932_; lean_object* v_args_3933_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3940_; lean_object* v___y_3941_; lean_object* v___x_3954_; lean_object* v___y_3956_; lean_object* v___y_3957_; lean_object* v___y_3958_; lean_object* v___y_3959_; lean_object* v___y_3960_; lean_object* v___y_3961_; lean_object* v_only_3962_; lean_object* v___y_3963_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3986_; lean_object* v___y_3987_; lean_object* v_unfold_3988_; lean_object* v___y_3989_; lean_object* v___y_3990_; lean_object* v___y_3991_; lean_object* v___y_3992_; lean_object* v___y_3993_; lean_object* v___y_3994_; lean_object* v___y_3995_; lean_object* v___y_3996_; lean_object* v_squeeze_4018_; lean_object* v___y_4019_; lean_object* v___y_4020_; lean_object* v___y_4021_; lean_object* v___y_4022_; lean_object* v___y_4023_; lean_object* v___y_4024_; lean_object* v___y_4025_; lean_object* v___y_4026_; lean_object* v___x_4036_; uint8_t v___x_4037_; 
v___x_3767_ = lean_unsigned_to_nat(0u);
v_tk_3894_ = l_Lean_Syntax_getArg(v_stx_3721_, v___x_3767_);
v___x_3954_ = lean_unsigned_to_nat(1u);
v___x_4036_ = l_Lean_Syntax_getArg(v_stx_3721_, v___x_3954_);
v___x_4037_ = l_Lean_Syntax_isNone(v___x_4036_);
if (v___x_4037_ == 0)
{
uint8_t v___x_4038_; 
lean_inc(v___x_4036_);
v___x_4038_ = l_Lean_Syntax_matchesNull(v___x_4036_, v___x_3954_);
if (v___x_4038_ == 0)
{
lean_dec(v___x_4036_);
lean_dec(v_tk_3894_);
lean_dec(v_stx_3721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_squeeze_4041_; lean_object* v___x_4042_; 
v_squeeze_4041_ = l_Lean_Syntax_getArg(v___x_4036_, v___x_3767_);
lean_dec(v___x_4036_);
v___x_4042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4042_, 0, v_squeeze_4041_);
v_squeeze_4018_ = v___x_4042_;
v___y_4019_ = v_a_3722_;
v___y_4020_ = v_a_3723_;
v___y_4021_ = v_a_3724_;
v___y_4022_ = v_a_3725_;
v___y_4023_ = v_a_3726_;
v___y_4024_ = v_a_3727_;
v___y_4025_ = v_a_3728_;
v___y_4026_ = v_a_3729_;
goto v___jp_4017_;
}
}
else
{
lean_object* v___x_4043_; 
lean_dec(v___x_4036_);
v___x_4043_ = lean_box(0);
v_squeeze_4018_ = v___x_4043_;
v___y_4019_ = v_a_3722_;
v___y_4020_ = v_a_3723_;
v___y_4021_ = v_a_3724_;
v___y_4022_ = v_a_3725_;
v___y_4023_ = v_a_3726_;
v___y_4024_ = v_a_3727_;
v___y_4025_ = v_a_3728_;
v___y_4026_ = v_a_3729_;
goto v___jp_4017_;
}
v___jp_3768_:
{
lean_object* v___x_3791_; lean_object* v___x_3792_; 
lean_inc_ref(v___y_3780_);
v___x_3791_ = l_Array_append___redArg(v___y_3780_, v___y_3790_);
lean_dec_ref(v___y_3790_);
lean_inc(v___y_3781_);
lean_inc(v___y_3779_);
v___x_3792_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3792_, 0, v___y_3779_);
lean_ctor_set(v___x_3792_, 1, v___y_3781_);
lean_ctor_set(v___x_3792_, 2, v___x_3791_);
if (lean_obj_tag(v___y_3788_) == 1)
{
lean_object* v_val_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; 
v_val_3793_ = lean_ctor_get(v___y_3788_, 0);
lean_inc(v_val_3793_);
lean_dec_ref_known(v___y_3788_, 1);
v___x_3794_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4));
v___x_3795_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__4));
lean_inc_n(v___y_3779_, 4);
v___x_3796_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3796_, 0, v___y_3779_);
lean_ctor_set(v___x_3796_, 1, v___x_3795_);
lean_inc_ref(v___y_3780_);
v___x_3797_ = l_Array_append___redArg(v___y_3780_, v_val_3793_);
lean_dec(v_val_3793_);
lean_inc(v___y_3781_);
v___x_3798_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3798_, 0, v___y_3779_);
lean_ctor_set(v___x_3798_, 1, v___y_3781_);
lean_ctor_set(v___x_3798_, 2, v___x_3797_);
v___x_3799_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__5));
v___x_3800_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3800_, 0, v___y_3779_);
lean_ctor_set(v___x_3800_, 1, v___x_3799_);
v___x_3801_ = l_Lean_Syntax_node3(v___y_3779_, v___x_3794_, v___x_3796_, v___x_3798_, v___x_3800_);
v___x_3802_ = l_Array_mkArray1___redArg(v___x_3801_);
v___y_3732_ = v___y_3769_;
v___y_3733_ = v___y_3770_;
v___y_3734_ = v___y_3771_;
v___y_3735_ = v___y_3772_;
v___y_3736_ = v___y_3773_;
v___y_3737_ = v___y_3774_;
v___y_3738_ = v___y_3775_;
v___y_3739_ = v___y_3776_;
v___y_3740_ = v___y_3777_;
v___y_3741_ = v___y_3779_;
v___y_3742_ = v___y_3778_;
v___y_3743_ = v___y_3780_;
v___y_3744_ = v___y_3781_;
v___y_3745_ = v___x_3792_;
v___y_3746_ = v___y_3782_;
v___y_3747_ = v___y_3783_;
v___y_3748_ = v___y_3785_;
v___y_3749_ = v___y_3784_;
v___y_3750_ = v___y_3786_;
v___y_3751_ = v___y_3787_;
v___y_3752_ = v___y_3789_;
v___y_3753_ = v___x_3802_;
goto v___jp_3731_;
}
else
{
lean_object* v___x_3803_; 
lean_dec(v___y_3788_);
v___x_3803_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0));
v___y_3732_ = v___y_3769_;
v___y_3733_ = v___y_3770_;
v___y_3734_ = v___y_3771_;
v___y_3735_ = v___y_3772_;
v___y_3736_ = v___y_3773_;
v___y_3737_ = v___y_3774_;
v___y_3738_ = v___y_3775_;
v___y_3739_ = v___y_3776_;
v___y_3740_ = v___y_3777_;
v___y_3741_ = v___y_3779_;
v___y_3742_ = v___y_3778_;
v___y_3743_ = v___y_3780_;
v___y_3744_ = v___y_3781_;
v___y_3745_ = v___x_3792_;
v___y_3746_ = v___y_3782_;
v___y_3747_ = v___y_3783_;
v___y_3748_ = v___y_3785_;
v___y_3749_ = v___y_3784_;
v___y_3750_ = v___y_3786_;
v___y_3751_ = v___y_3787_;
v___y_3752_ = v___y_3789_;
v___y_3753_ = v___x_3803_;
goto v___jp_3731_;
}
}
v___jp_3804_:
{
lean_object* v___x_3827_; lean_object* v___x_3828_; 
lean_inc_ref(v___y_3816_);
v___x_3827_ = l_Array_append___redArg(v___y_3816_, v___y_3826_);
lean_dec_ref(v___y_3826_);
lean_inc(v___y_3817_);
lean_inc(v___y_3814_);
v___x_3828_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3828_, 0, v___y_3814_);
lean_ctor_set(v___x_3828_, 1, v___y_3817_);
lean_ctor_set(v___x_3828_, 2, v___x_3827_);
if (lean_obj_tag(v___y_3805_) == 1)
{
lean_object* v_val_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; 
v_val_3829_ = lean_ctor_get(v___y_3805_, 0);
lean_inc(v_val_3829_);
lean_dec_ref_known(v___y_3805_, 1);
v___x_3830_ = l_Lean_SourceInfo_fromRef(v_val_3829_, v___x_3764_);
lean_dec(v_val_3829_);
v___x_3831_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__6));
v___x_3832_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3830_);
lean_ctor_set(v___x_3832_, 1, v___x_3831_);
v___x_3833_ = l_Array_mkArray1___redArg(v___x_3832_);
v___y_3769_ = v___y_3806_;
v___y_3770_ = v___y_3807_;
v___y_3771_ = v___x_3828_;
v___y_3772_ = v___y_3808_;
v___y_3773_ = v___y_3809_;
v___y_3774_ = v___y_3810_;
v___y_3775_ = v___y_3811_;
v___y_3776_ = v___y_3812_;
v___y_3777_ = v___y_3813_;
v___y_3778_ = v___y_3815_;
v___y_3779_ = v___y_3814_;
v___y_3780_ = v___y_3816_;
v___y_3781_ = v___y_3817_;
v___y_3782_ = v___y_3818_;
v___y_3783_ = v___y_3819_;
v___y_3784_ = v___y_3821_;
v___y_3785_ = v___y_3820_;
v___y_3786_ = v___y_3822_;
v___y_3787_ = v___y_3823_;
v___y_3788_ = v___y_3825_;
v___y_3789_ = v___y_3824_;
v___y_3790_ = v___x_3833_;
goto v___jp_3768_;
}
else
{
lean_object* v___x_3834_; 
v___x_3834_ = l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0(v___y_3805_);
lean_dec(v___y_3805_);
v___y_3769_ = v___y_3806_;
v___y_3770_ = v___y_3807_;
v___y_3771_ = v___x_3828_;
v___y_3772_ = v___y_3808_;
v___y_3773_ = v___y_3809_;
v___y_3774_ = v___y_3810_;
v___y_3775_ = v___y_3811_;
v___y_3776_ = v___y_3812_;
v___y_3777_ = v___y_3813_;
v___y_3778_ = v___y_3815_;
v___y_3779_ = v___y_3814_;
v___y_3780_ = v___y_3816_;
v___y_3781_ = v___y_3817_;
v___y_3782_ = v___y_3818_;
v___y_3783_ = v___y_3819_;
v___y_3784_ = v___y_3821_;
v___y_3785_ = v___y_3820_;
v___y_3786_ = v___y_3822_;
v___y_3787_ = v___y_3823_;
v___y_3788_ = v___y_3825_;
v___y_3789_ = v___y_3824_;
v___y_3790_ = v___x_3834_;
goto v___jp_3768_;
}
}
v___jp_3835_:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; 
lean_inc_ref(v___y_3846_);
v___x_3857_ = l_Array_append___redArg(v___y_3846_, v___y_3856_);
lean_dec_ref(v___y_3856_);
lean_inc(v___y_3847_);
lean_inc(v___y_3844_);
v___x_3858_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3858_, 0, v___y_3844_);
lean_ctor_set(v___x_3858_, 1, v___y_3847_);
lean_ctor_set(v___x_3858_, 2, v___x_3857_);
v___x_3859_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__6));
if (!lean_is_scalar(v___y_3849_))
{
lean_object* v_val_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; 
v_val_3861_ = lean_ctor_get(v___y_3849_, 0);
lean_inc(v_val_3861_);
lean_dec_ref_known(v___y_3849_, 1);
v___x_3862_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0));
v___x_3863_ = lean_array_push(v___x_3862_, v_val_3861_);
v___y_3805_ = v___y_3836_;
v___y_3806_ = v___y_3837_;
v___y_3807_ = v___y_3838_;
v___y_3808_ = v___y_3839_;
v___y_3809_ = v___y_3840_;
v___y_3810_ = v___y_3841_;
v___y_3811_ = v___y_3842_;
v___y_3812_ = v___y_3843_;
v___y_3813_ = v___x_3858_;
v___y_3814_ = v___y_3844_;
v___y_3815_ = v___y_3845_;
v___y_3816_ = v___y_3846_;
v___y_3817_ = v___y_3847_;
v___y_3818_ = v___y_3848_;
v___y_3819_ = v___x_3859_;
v___y_3820_ = v___y_3851_;
v___y_3821_ = v___y_3850_;
v___y_3822_ = v___y_3852_;
v___y_3823_ = v___y_3853_;
v___y_3824_ = v___y_3855_;
v___y_3825_ = v___y_3854_;
v___y_3826_ = v___x_3863_;
goto v___jp_3804_;
}
else
{
lean_object* v___x_3860_; 
v___x_3860_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0___closed__0));
v___y_3805_ = v___y_3836_;
v___y_3806_ = v___y_3837_;
v___y_3807_ = v___y_3838_;
v___y_3808_ = v___y_3839_;
v___y_3809_ = v___y_3840_;
v___y_3810_ = v___y_3841_;
v___y_3811_ = v___y_3842_;
v___y_3812_ = v___y_3843_;
v___y_3813_ = v___x_3858_;
v___y_3814_ = v___y_3844_;
v___y_3815_ = v___y_3845_;
v___y_3816_ = v___y_3846_;
v___y_3817_ = v___y_3847_;
v___y_3818_ = v___y_3848_;
v___y_3819_ = v___x_3859_;
v___y_3820_ = v___y_3851_;
v___y_3821_ = v___y_3850_;
v___y_3822_ = v___y_3852_;
v___y_3823_ = v___y_3853_;
v___y_3824_ = v___y_3855_;
v___y_3825_ = v___y_3854_;
v___y_3826_ = v___x_3860_;
goto v___jp_3804_;
}
}
v___jp_3864_:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; 
lean_inc_ref(v___y_3874_);
v___x_3886_ = l_Array_append___redArg(v___y_3874_, v___y_3885_);
lean_dec_ref(v___y_3885_);
lean_inc(v___y_3875_);
lean_inc(v___y_3872_);
v___x_3887_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3887_, 0, v___y_3872_);
lean_ctor_set(v___x_3887_, 1, v___y_3875_);
lean_ctor_set(v___x_3887_, 2, v___x_3886_);
if (lean_obj_tag(v___y_3880_) == 1)
{
lean_object* v_val_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v_val_3888_ = lean_ctor_get(v___y_3880_, 0);
lean_inc(v_val_3888_);
lean_dec_ref_known(v___y_3880_, 1);
v___x_3889_ = l_Lean_SourceInfo_fromRef(v_val_3888_, v___x_3764_);
lean_dec(v_val_3888_);
v___x_3890_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__9));
v___x_3891_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3889_);
lean_ctor_set(v___x_3891_, 1, v___x_3890_);
v___x_3892_ = l_Array_mkArray1___redArg(v___x_3891_);
v___y_3836_ = v___y_3865_;
v___y_3837_ = v___y_3866_;
v___y_3838_ = v___y_3867_;
v___y_3839_ = v___y_3868_;
v___y_3840_ = v___x_3887_;
v___y_3841_ = v___y_3869_;
v___y_3842_ = v___y_3870_;
v___y_3843_ = v___y_3871_;
v___y_3844_ = v___y_3872_;
v___y_3845_ = v___y_3873_;
v___y_3846_ = v___y_3874_;
v___y_3847_ = v___y_3875_;
v___y_3848_ = v___y_3876_;
v___y_3849_ = v___y_3877_;
v___y_3850_ = v___y_3879_;
v___y_3851_ = v___y_3878_;
v___y_3852_ = v___y_3881_;
v___y_3853_ = v___y_3882_;
v___y_3854_ = v___y_3884_;
v___y_3855_ = v___y_3883_;
v___y_3856_ = v___x_3892_;
goto v___jp_3835_;
}
else
{
lean_object* v___x_3893_; 
v___x_3893_ = l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0(v___y_3880_);
lean_dec(v___y_3880_);
v___y_3836_ = v___y_3865_;
v___y_3837_ = v___y_3866_;
v___y_3838_ = v___y_3867_;
v___y_3839_ = v___y_3868_;
v___y_3840_ = v___x_3887_;
v___y_3841_ = v___y_3869_;
v___y_3842_ = v___y_3870_;
v___y_3843_ = v___y_3871_;
v___y_3844_ = v___y_3872_;
v___y_3845_ = v___y_3873_;
v___y_3846_ = v___y_3874_;
v___y_3847_ = v___y_3875_;
v___y_3848_ = v___y_3876_;
v___y_3849_ = v___y_3877_;
v___y_3850_ = v___y_3879_;
v___y_3851_ = v___y_3878_;
v___y_3852_ = v___y_3881_;
v___y_3853_ = v___y_3882_;
v___y_3854_ = v___y_3884_;
v___y_3855_ = v___y_3883_;
v___y_3856_ = v___x_3893_;
goto v___jp_3835_;
}
}
v___jp_3895_:
{
lean_object* v_ref_3911_; uint8_t v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; 
v_ref_3911_ = lean_ctor_get(v___y_3908_, 2);
v___x_3912_ = 0;
v___x_3913_ = l_Lean_SourceInfo_fromRef(v_ref_3911_, v___x_3912_);
v___x_3914_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__1));
v___x_3915_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__2));
v___x_3916_ = l_Lean_SourceInfo_fromRef(v_tk_3894_, v___x_3764_);
lean_dec(v_tk_3894_);
v___x_3917_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3916_);
lean_ctor_set(v___x_3917_, 1, v___x_3914_);
v___x_3918_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__2));
v___x_3919_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3, &l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3_once, _init_l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__1___closed__3);
if (lean_obj_tag(v___y_3909_) == 1)
{
lean_object* v_val_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; 
v_val_3920_ = lean_ctor_get(v___y_3909_, 0);
lean_inc(v_val_3920_);
lean_dec_ref_known(v___y_3909_, 1);
v___x_3921_ = l_Lean_SourceInfo_fromRef(v_val_3920_, v___x_3764_);
lean_dec(v_val_3920_);
v___x_3922_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__1));
v___x_3923_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3923_, 0, v___x_3921_);
lean_ctor_set(v___x_3923_, 1, v___x_3922_);
v___x_3924_ = l_Array_mkArray1___redArg(v___x_3923_);
v___y_3865_ = v___y_3896_;
v___y_3866_ = v___y_3897_;
v___y_3867_ = v___y_3898_;
v___y_3868_ = v___x_3917_;
v___y_3869_ = v___y_3899_;
v___y_3870_ = v___y_3900_;
v___y_3871_ = v___y_3901_;
v___y_3872_ = v___x_3913_;
v___y_3873_ = v___y_3902_;
v___y_3874_ = v___x_3919_;
v___y_3875_ = v___x_3918_;
v___y_3876_ = v___x_3912_;
v___y_3877_ = v___y_3910_;
v___y_3878_ = v___y_3903_;
v___y_3879_ = v___x_3915_;
v___y_3880_ = v___y_3904_;
v___y_3881_ = v___y_3905_;
v___y_3882_ = v___y_3906_;
v___y_3883_ = v___y_3908_;
v___y_3884_ = v___y_3907_;
v___y_3885_ = v___x_3924_;
goto v___jp_3864_;
}
else
{
lean_object* v___x_3925_; 
v___x_3925_ = l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___lam__0(v___y_3909_);
lean_dec(v___y_3909_);
v___y_3865_ = v___y_3896_;
v___y_3866_ = v___y_3897_;
v___y_3867_ = v___y_3898_;
v___y_3868_ = v___x_3917_;
v___y_3869_ = v___y_3899_;
v___y_3870_ = v___y_3900_;
v___y_3871_ = v___y_3901_;
v___y_3872_ = v___x_3913_;
v___y_3873_ = v___y_3902_;
v___y_3874_ = v___x_3919_;
v___y_3875_ = v___x_3918_;
v___y_3876_ = v___x_3912_;
v___y_3877_ = v___y_3910_;
v___y_3878_ = v___y_3903_;
v___y_3879_ = v___x_3915_;
v___y_3880_ = v___y_3904_;
v___y_3881_ = v___y_3905_;
v___y_3882_ = v___y_3906_;
v___y_3883_ = v___y_3908_;
v___y_3884_ = v___y_3907_;
v___y_3885_ = v___x_3925_;
goto v___jp_3864_;
}
}
v___jp_3926_:
{
lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; 
v___x_3942_ = lean_unsigned_to_nat(5u);
v___x_3943_ = l_Lean_Syntax_getArg(v___y_3928_, v___x_3942_);
lean_dec(v___y_3928_);
v___x_3944_ = l_Lean_Syntax_getOptional_x3f(v___y_3929_);
lean_dec(v___y_3929_);
if (!lean_is_scalar(v___x_3944_))
{
lean_object* v_val_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3953_; 
v_val_3946_ = lean_ctor_get(v___x_3944_, 0);
v_isSharedCheck_3953_ = !lean_is_exclusive(v___x_3944_);
if (v_isSharedCheck_3953_ == 0)
{
v___x_3948_ = v___x_3944_;
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_val_3946_);
lean_dec(v___x_3944_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3951_; 
if (v_isShared_3949_ == 0)
{
v___x_3951_ = v___x_3948_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v_val_3946_);
v___x_3951_ = v_reuseFailAlloc_3952_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
v___y_3896_ = v___y_3927_;
v___y_3897_ = v___y_3935_;
v___y_3898_ = v___y_3936_;
v___y_3899_ = v___x_3943_;
v___y_3900_ = v___y_3941_;
v___y_3901_ = v___y_3937_;
v___y_3902_ = v___y_3932_;
v___y_3903_ = v___y_3934_;
v___y_3904_ = v___y_3930_;
v___y_3905_ = v___y_3938_;
v___y_3906_ = v___y_3939_;
v___y_3907_ = v_args_3933_;
v___y_3908_ = v___y_3940_;
v___y_3909_ = v___y_3931_;
v___y_3910_ = v___x_3951_;
goto v___jp_3895_;
}
}
}
else
{
lean_object* v___x_3945_; 
v___x_3945_ = lean_box(0);
v___y_3896_ = v___y_3927_;
v___y_3897_ = v___y_3935_;
v___y_3898_ = v___y_3936_;
v___y_3899_ = v___x_3943_;
v___y_3900_ = v___y_3941_;
v___y_3901_ = v___y_3937_;
v___y_3902_ = v___y_3932_;
v___y_3903_ = v___y_3934_;
v___y_3904_ = v___y_3930_;
v___y_3905_ = v___y_3938_;
v___y_3906_ = v___y_3939_;
v___y_3907_ = v_args_3933_;
v___y_3908_ = v___y_3940_;
v___y_3909_ = v___y_3931_;
v___y_3910_ = v___x_3945_;
goto v___jp_3895_;
}
}
v___jp_3955_:
{
lean_object* v___x_3971_; uint8_t v___x_3972_; 
v___x_3971_ = l_Lean_Syntax_getArg(v___y_3956_, v___y_3959_);
v___x_3972_ = l_Lean_Syntax_isNone(v___x_3971_);
if (v___x_3972_ == 0)
{
uint8_t v___x_3973_; 
lean_inc(v___x_3971_);
v___x_3973_ = l_Lean_Syntax_matchesNull(v___x_3971_, v___x_3954_);
if (v___x_3973_ == 0)
{
lean_dec(v___x_3971_);
lean_dec(v_only_3962_);
lean_dec(v___y_3961_);
lean_dec(v___y_3960_);
lean_dec(v___y_3958_);
lean_dec(v___y_3957_);
lean_dec(v___y_3956_);
lean_dec(v_tk_3894_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3976_; lean_object* v___x_3977_; uint8_t v___x_3978_; 
v___x_3976_ = l_Lean_Syntax_getArg(v___x_3971_, v___x_3767_);
lean_dec(v___x_3971_);
v___x_3977_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__4));
lean_inc(v___x_3976_);
v___x_3978_ = l_Lean_Syntax_isOfKind(v___x_3976_, v___x_3977_);
if (v___x_3978_ == 0)
{
lean_dec(v___x_3976_);
lean_dec(v_only_3962_);
lean_dec(v___y_3961_);
lean_dec(v___y_3960_);
lean_dec(v___y_3958_);
lean_dec(v___y_3957_);
lean_dec(v___y_3956_);
lean_dec(v_tk_3894_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_3981_; lean_object* v_args_3982_; lean_object* v___x_3983_; 
v___x_3981_ = l_Lean_Syntax_getArg(v___x_3976_, v___x_3954_);
lean_dec(v___x_3976_);
v_args_3982_ = l_Lean_Syntax_getArgs(v___x_3981_);
lean_dec(v___x_3981_);
v___x_3983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3983_, 0, v_args_3982_);
v___y_3927_ = v_only_3962_;
v___y_3928_ = v___y_3956_;
v___y_3929_ = v___y_3958_;
v___y_3930_ = v___y_3957_;
v___y_3931_ = v___y_3960_;
v___y_3932_ = v___y_3961_;
v_args_3933_ = v___x_3983_;
v___y_3934_ = v___y_3963_;
v___y_3935_ = v___y_3964_;
v___y_3936_ = v___y_3965_;
v___y_3937_ = v___y_3966_;
v___y_3938_ = v___y_3967_;
v___y_3939_ = v___y_3968_;
v___y_3940_ = v___y_3969_;
v___y_3941_ = v___y_3970_;
goto v___jp_3926_;
}
}
}
else
{
lean_object* v___x_3984_; 
lean_dec(v___x_3971_);
v___x_3984_ = lean_box(0);
v___y_3927_ = v_only_3962_;
v___y_3928_ = v___y_3956_;
v___y_3929_ = v___y_3958_;
v___y_3930_ = v___y_3957_;
v___y_3931_ = v___y_3960_;
v___y_3932_ = v___y_3961_;
v_args_3933_ = v___x_3984_;
v___y_3934_ = v___y_3963_;
v___y_3935_ = v___y_3964_;
v___y_3936_ = v___y_3965_;
v___y_3937_ = v___y_3966_;
v___y_3938_ = v___y_3967_;
v___y_3939_ = v___y_3968_;
v___y_3940_ = v___y_3969_;
v___y_3941_ = v___y_3970_;
goto v___jp_3926_;
}
}
v___jp_3985_:
{
lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; uint8_t v___x_4000_; 
v___x_3997_ = lean_unsigned_to_nat(3u);
v___x_3998_ = l_Lean_Syntax_getArg(v_stx_3721_, v___x_3997_);
lean_dec(v_stx_3721_);
v___x_3999_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__2));
lean_inc(v___x_3998_);
v___x_4000_ = l_Lean_Syntax_isOfKind(v___x_3998_, v___x_3999_);
if (v___x_4000_ == 0)
{
lean_dec(v___x_3998_);
lean_dec(v_unfold_3988_);
lean_dec(v___y_3987_);
lean_dec(v_tk_3894_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_4003_; lean_object* v___x_4004_; uint8_t v___x_4005_; 
v___x_4003_ = l_Lean_Syntax_getArg(v___x_3998_, v___x_3767_);
v___x_4004_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___closed__8));
lean_inc(v___x_4003_);
v___x_4005_ = l_Lean_Syntax_isOfKind(v___x_4003_, v___x_4004_);
if (v___x_4005_ == 0)
{
lean_dec(v___x_4003_);
lean_dec(v___x_3998_);
lean_dec(v_unfold_3988_);
lean_dec(v___y_3987_);
lean_dec(v_tk_3894_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v___x_4008_; lean_object* v___x_4009_; uint8_t v___x_4010_; 
v___x_4008_ = l_Lean_Syntax_getArg(v___x_3998_, v___x_3954_);
v___x_4009_ = l_Lean_Syntax_getArg(v___x_3998_, v___y_3986_);
v___x_4010_ = l_Lean_Syntax_isNone(v___x_4009_);
if (v___x_4010_ == 0)
{
uint8_t v___x_4011_; 
lean_inc(v___x_4009_);
v___x_4011_ = l_Lean_Syntax_matchesNull(v___x_4009_, v___x_3954_);
if (v___x_4011_ == 0)
{
lean_dec(v___x_4009_);
lean_dec(v___x_4008_);
lean_dec(v___x_4003_);
lean_dec(v___x_3998_);
lean_dec(v_unfold_3988_);
lean_dec(v___y_3987_);
lean_dec(v_tk_3894_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_only_4014_; lean_object* v___x_4015_; 
v_only_4014_ = l_Lean_Syntax_getArg(v___x_4009_, v___x_3767_);
lean_dec(v___x_4009_);
v___x_4015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4015_, 0, v_only_4014_);
v___y_3956_ = v___x_3998_;
v___y_3957_ = v_unfold_3988_;
v___y_3958_ = v___x_4008_;
v___y_3959_ = v___x_3997_;
v___y_3960_ = v___y_3987_;
v___y_3961_ = v___x_4003_;
v_only_3962_ = v___x_4015_;
v___y_3963_ = v___y_3989_;
v___y_3964_ = v___y_3990_;
v___y_3965_ = v___y_3991_;
v___y_3966_ = v___y_3992_;
v___y_3967_ = v___y_3993_;
v___y_3968_ = v___y_3994_;
v___y_3969_ = v___y_3995_;
v___y_3970_ = v___y_3996_;
goto v___jp_3955_;
}
}
else
{
lean_object* v___x_4016_; 
lean_dec(v___x_4009_);
v___x_4016_ = lean_box(0);
v___y_3956_ = v___x_3998_;
v___y_3957_ = v_unfold_3988_;
v___y_3958_ = v___x_4008_;
v___y_3959_ = v___x_3997_;
v___y_3960_ = v___y_3987_;
v___y_3961_ = v___x_4003_;
v_only_3962_ = v___x_4016_;
v___y_3963_ = v___y_3989_;
v___y_3964_ = v___y_3990_;
v___y_3965_ = v___y_3991_;
v___y_3966_ = v___y_3992_;
v___y_3967_ = v___y_3993_;
v___y_3968_ = v___y_3994_;
v___y_3969_ = v___y_3995_;
v___y_3970_ = v___y_3996_;
goto v___jp_3955_;
}
}
}
}
v___jp_4017_:
{
lean_object* v___x_4027_; lean_object* v___x_4028_; uint8_t v___x_4029_; 
v___x_4027_ = lean_unsigned_to_nat(2u);
v___x_4028_ = l_Lean_Syntax_getArg(v_stx_3721_, v___x_4027_);
v___x_4029_ = l_Lean_Syntax_isNone(v___x_4028_);
if (v___x_4029_ == 0)
{
uint8_t v___x_4030_; 
lean_inc(v___x_4028_);
v___x_4030_ = l_Lean_Syntax_matchesNull(v___x_4028_, v___x_3954_);
if (v___x_4030_ == 0)
{
lean_dec(v___x_4028_);
lean_dec(v_squeeze_4018_);
lean_dec(v_tk_3894_);
lean_dec(v_stx_3721_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore_spec__0___redArg();
}
else
{
lean_object* v_unfold_4033_; lean_object* v___x_4034_; 
v_unfold_4033_ = l_Lean_Syntax_getArg(v___x_4028_, v___x_3767_);
lean_dec(v___x_4028_);
v___x_4034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4034_, 0, v_unfold_4033_);
v___y_3986_ = v___x_4027_;
v___y_3987_ = v_squeeze_4018_;
v_unfold_3988_ = v___x_4034_;
v___y_3989_ = v___y_4019_;
v___y_3990_ = v___y_4020_;
v___y_3991_ = v___y_4021_;
v___y_3992_ = v___y_4022_;
v___y_3993_ = v___y_4023_;
v___y_3994_ = v___y_4024_;
v___y_3995_ = v___y_4025_;
v___y_3996_ = v___y_4026_;
goto v___jp_3985_;
}
}
else
{
lean_object* v___x_4035_; 
lean_dec(v___x_4028_);
v___x_4035_ = lean_box(0);
v___y_3986_ = v___x_4027_;
v___y_3987_ = v_squeeze_4018_;
v_unfold_3988_ = v___x_4035_;
v___y_3989_ = v___y_4019_;
v___y_3990_ = v___y_4020_;
v___y_3991_ = v___y_4021_;
v___y_3992_ = v___y_4022_;
v___y_3993_ = v___y_4023_;
v___y_3994_ = v___y_4024_;
v___y_3995_ = v___y_4025_;
v___y_3996_ = v___y_4026_;
goto v___jp_3985_;
}
}
}
v___jp_3731_:
{
lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; 
lean_inc_ref(v___y_3743_);
v___x_3754_ = l_Array_append___redArg(v___y_3743_, v___y_3753_);
lean_dec_ref(v___y_3753_);
lean_inc_n(v___y_3744_, 2);
lean_inc_n(v___y_3741_, 4);
v___x_3755_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3755_, 0, v___y_3741_);
lean_ctor_set(v___x_3755_, 1, v___y_3744_);
lean_ctor_set(v___x_3755_, 2, v___x_3754_);
v___x_3756_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore___lam__7___closed__5));
v___x_3757_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3757_, 0, v___y_3741_);
lean_ctor_set(v___x_3757_, 1, v___x_3756_);
v___x_3758_ = l_Lean_Syntax_node2(v___y_3741_, v___y_3744_, v___x_3757_, v___y_3737_);
lean_inc(v___y_3747_);
v___x_3759_ = l_Lean_Syntax_node5(v___y_3741_, v___y_3747_, v___y_3742_, v___y_3734_, v___y_3745_, v___x_3755_, v___x_3758_);
lean_inc(v___y_3749_);
v___x_3760_ = l_Lean_Syntax_node4(v___y_3741_, v___y_3749_, v___y_3735_, v___y_3736_, v___y_3740_, v___x_3759_);
return l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaCore(v___y_3746_, v___x_3760_, v___y_3748_, v___y_3732_, v___y_3733_, v___y_3739_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3738_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___boxed(lean_object* v_stx_4044_, lean_object* v_a_4045_, lean_object* v_a_4046_, lean_object* v_a_4047_, lean_object* v_a_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_, lean_object* v_a_4051_, lean_object* v_a_4052_, lean_object* v_a_4053_){
_start:
{
lean_object* v_res_4054_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang(v_stx_4044_, v_a_4045_, v_a_4046_, v_a_4047_, v_a_4048_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_);
v_res_4054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4054_, 0, _res.v0);
}
lean_dec(v_a_4052_);
lean_dec_ref(v_a_4051_);
lean_dec(v_a_4050_);
lean_dec_ref(v_a_4049_);
lean_dec(v_a_4048_);
lean_dec_ref(v_a_4047_);
lean_dec(v_a_4046_);
lean_dec_ref(v_a_4045_);
return v_res_4054_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1(){
_start:
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; 
v___x_4063_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_4064_ = ((lean_object*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___closed__0));
v___x_4065_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___closed__1));
v___x_4066_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4063_, v___x_4064_, v___x_4065_, v___x_4066_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___boxed(lean_object* v_a_4069_){
_start:
{
lean_object* v_res_4070_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1();
v_res_4070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4070_, 0, _res.v0);
}
return v_res_4070_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_App(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Simpa(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_initFn_00___x40_Lean_Elab_Tactic_Simpa_2098002731____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_linter_unnecessarySimpa = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_linter_unnecessarySimpa);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpa___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpa_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Simpa_0__Lean_Elab_Tactic_Simpa_evalSimpaUsingBang___regBuiltin_Lean_Elab_Tactic_Simpa_evalSimpaUsingBang__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Simpa(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Lean_Elab_App(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Simpa(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Simpa(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Simpa(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Simpa(builtin);
}
#ifdef __cplusplus
}
#endif
